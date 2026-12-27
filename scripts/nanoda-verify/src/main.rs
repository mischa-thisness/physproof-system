//! Standalone native independent Lean 4 kernel verifier using exact upstream `nanoda_lib 0.4.33`
//! (`rev 7aa17cf6d5aca6a298db935f5a317076db2d1e25`, matching `physproof-live/crates/physproof-kernel`).

mod standard_axioms;

use flate2::read::GzDecoder;
use nanoda_lib::env::{Declar, EnvLimit};
use nanoda_lib::parser::parse_export_file;
use nanoda_lib::util::Config;
use serde::Serialize;
use std::env;
use std::fs;
use std::io::{Cursor, Read};
use std::process;
use std::thread;

#[derive(Serialize)]
struct VerifyReport {
    ok: bool,
    engine: &'static str,
    lean_version: String,
    exporter: String,
    format_version: String,
    decls_checked: usize,
    theorems: usize,
    axioms: Vec<String>,
    standard_axioms_only: bool,
    target_name: String,
    target_found: bool,
    target_is_proof: bool,
    error: Option<String>,
}

fn parse_meta(raw: &[u8]) -> (String, String, String) {
    let first = raw.split(|&b| b == b'\n').next().unwrap_or(&[]);
    if let Ok(v) = serde_json::from_slice::<serde_json::Value>(first) {
        if let Some(m) = v.get("meta") {
            let lv = m
                .get("lean")
                .and_then(|x| x.get("version"))
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            let en = m
                .get("exporter")
                .and_then(|x| x.get("name"))
                .and_then(|x| x.as_str())
                .unwrap_or("lean4export");
            let ev = m
                .get("exporter")
                .and_then(|x| x.get("version"))
                .and_then(|x| x.as_str())
                .unwrap_or("");
            let exp = if ev.is_empty() {
                en.to_string()
            } else {
                format!("{en} {ev}")
            };
            let fv = m
                .get("format")
                .and_then(|x| x.get("version"))
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .to_string();
            return (lv, exp, fv);
        }
    }
    (String::new(), String::new(), String::new())
}

fn verify_bytes(raw: &[u8], target: &str) -> VerifyReport {
    let (lean_version, exporter, format_version) = parse_meta(raw);
    let cfg: Config = serde_json::from_str(
        r#"{
            "use_stdin": true,
            "unpermitted_axiom_hard_error": false,
            "unsafe_permit_all_axioms": true,
            "num_threads": 1,
            "nat_extension": true,
            "string_extension": true,
            "print_axioms": false,
            "print_success_message": false
        }"#,
    )
    .expect("static nanoda config must deserialize");

    let (export_file, _skipped) = match parse_export_file(Cursor::new(raw), cfg) {
        Ok(x) => x,
        Err(e) => {
            return VerifyReport {
                ok: false,
                engine: "nanoda_lib 0.4.33 (native)",
                lean_version,
                exporter,
                format_version,
                decls_checked: 0,
                theorems: 0,
                axioms: vec![],
                standard_axioms_only: false,
                target_name: target.to_string(),
                target_found: false,
                target_is_proof: false,
                error: Some(format!("parse_export_file failed: {e}")),
            };
        }
    };

    let total = export_file.declars.len();
    let mut theorems = 0usize;
    let mut axioms: Vec<String> = Vec::new();
    let mut forged_axioms: Vec<String> = Vec::new();
    let mut target_found = false;
    let mut target_is_proof = false;

    for (_name_ptr, declar) in export_file.declars.iter() {
        export_file.check_declar(declar);
        let d_name =
            export_file.with_ctx(|ctx| format!("{:?}", ctx.debug_print(declar.info().name)));
        match declar {
            Declar::Axiom { info } => {
                if !export_file.with_ctx(|ctx| standard_axioms::is_canonical_standard_axiom(&export_file, ctx, info)) {
                    forged_axioms.push(d_name.clone());
                }
                axioms.push(d_name);
            }
            Declar::Theorem { val, .. } => {
                theorems += 1;
                if !target.is_empty() && d_name == target {
                    target_found = true;
                    let is_p = export_file.with_tc(EnvLimit::ByName(declar.info().name), |tc| {
                        let (p, _) = tc.is_proof(*val);
                        p
                    });
                    target_is_proof = is_p;
                }
            }
            Declar::Definition { .. } => {
                if !target.is_empty() && d_name == target {
                    target_found = true;
                }
            }
            _ => {}
        }
    }

    axioms.sort();
    axioms.dedup();
    let standard_axioms_only = forged_axioms.is_empty();
    let ok = standard_axioms_only && (target.is_empty() || (target_found && target_is_proof));
    let error = if ok {
        None
    } else if !standard_axioms_only {
        Some(format!("non-standard axioms: {forged_axioms:?}"))
    } else if !target_found {
        Some(format!("target declaration not found: {target}"))
    } else {
        Some(format!("target is not a proof: {target}"))
    };

    VerifyReport {
        ok,
        engine: "nanoda_lib 0.4.33 (native)",
        lean_version,
        exporter,
        format_version,
        decls_checked: total,
        theorems,
        axioms,
        standard_axioms_only,
        target_name: target.to_string(),
        target_found,
        target_is_proof,
        error,
    }
}

/// The input path and the target, which is empty if none is given. An argument that is not understood is an error, so
/// that a misspelt `--target` cannot switch off the check of the target.
fn parse_args(args: &[String]) -> Result<(String, String), String> {
    let mut input_path = String::new();
    let mut target = String::new();
    let mut rest = args.iter();
    while let Some(flag) = rest.next() {
        let slot = match flag.as_str() {
            "--input" | "-i" => &mut input_path,
            "--target" | "-t" => &mut target,
            _ => return Err(format!("unknown argument: {flag}")),
        };
        match rest.next() {
            Some(value) if !value.is_empty() && !value.starts_with('-') => *slot = value.clone(),
            _ => return Err(format!("{flag} needs a value")),
        }
    }
    if input_path.is_empty() {
        return Err("--input is missing".to_string());
    }
    Ok((input_path, target))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let (input_path, target) = parse_args(&args).unwrap_or_else(|e| {
        eprintln!("{e}\nUsage: nanoda-verify --input <path.ndjson[.gz]> [--target <DeclName>]");
        process::exit(2);
    });

    let raw_file = fs::read(&input_path).unwrap_or_else(|e| {
        eprintln!("Failed to read {input_path}: {e}");
        process::exit(2);
    });
    let raw = if input_path.ends_with(".gz") || (raw_file.len() >= 2 && raw_file[0] == 0x1f && raw_file[1] == 0x8b) {
        let mut dec = GzDecoder::new(Cursor::new(raw_file));
        let mut out = Vec::new();
        dec.read_to_end(&mut out).unwrap_or_else(|e| {
            eprintln!("Failed to gunzip {input_path}: {e}");
            process::exit(2);
        });
        out
    } else {
        raw_file
    };

    // Use a 32 MiB stack thread to handle deeply nested Lean kernel proof terms cleanly across OSes.
    let handle = thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || verify_bytes(&raw, &target))
        .expect("spawn verifier thread");
    let report = handle.join().expect("verifier thread panicked");
    println!("{}", serde_json::to_string(&report).unwrap());
    if !report.ok {
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &str) -> Result<(String, String), String> {
        parse_args(&words.split(' ').map(String::from).collect::<Vec<_>>())
    }

    #[test]
    fn arguments_that_are_not_understood_are_errors() {
        assert_eq!(args("--input f.gz"), Ok(("f.gz".into(), String::new())));
        assert_eq!(args("-i f.gz -t Foo"), Ok(("f.gz".into(), "Foo".into())));
        for wrong in ["--input f.gz --taget Foo", "--input f.gz --target", "--target --input f.gz", "--target Foo"] {
            assert!(args(wrong).is_err(), "{wrong}");
        }
    }

    /// `theorem claim : ∀ p : Prop, p := name`, where `name` is an axiom of that type.
    fn proof_of_everything(name: &str) -> String {
        [
            r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.37.0"}}}"#,
            r#"{"in":1,"str":{"pre":0,"str":"p"}}"#,
            &format!(r#"{{"in":2,"str":{{"pre":0,"str":"{name}"}}}}"#),
            r#"{"in":3,"str":{"pre":0,"str":"claim"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"bvar":0}"#,
            r#"{"ie":2,"forallE":{"binderInfo":"default","body":1,"name":1,"type":0}}"#,
            r#"{"ie":3,"const":{"name":2,"us":[]}}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":2}}"#,
            r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":2,"value":3}}"#,
        ]
        .join("\n")
    }

    #[test]
    fn an_axiom_with_a_standard_name_needs_the_standard_type() {
        for name in ["propext", "sorryAx"] {
            let report = verify_bytes(proof_of_everything(name).as_bytes(), "claim");
            assert!(report.target_found && report.target_is_proof, "{:?}", report.error);
            assert!(!report.standard_axioms_only && !report.ok);
            assert_eq!(report.error, Some(format!("non-standard axioms: [\"{name}\"]")));
        }
    }
}
