//! Hermetic single-threaded WebAssembly (`wasm32-unknown-unknown`) Lean 4 independent kernel
//! wrapping upstream `nanoda_lib 0.4.33` (`rev 7aa17cf6d5aca6a298db935f5a317076db2d1e25`),
//! for the 3-axis CI gate (raw NDJSON size, peak 1T Wasm linear memory, and single-threaded verify time).
//!
//! This is not the `kernel.wasm` of the site. That one, `physproof-live/crates/physproof-kernel`, wraps the same
//! `nanoda_lib` and does more work: it checks the file before parsing, checks the types of the axioms and collects the
//! axioms below the target. A closure just under a limit here can be over it there.

use nanoda_lib::env::{Declar, EnvLimit};
use nanoda_lib::parser::parse_export_file;
use nanoda_lib::util::Config;
use serde::Serialize;
use std::io::Cursor;
use std::slice;

#[link(wasm_import_module = "env")]
extern "C" {
    fn on_progress(checked: u32, total: u32);
}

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

#[no_mangle]
pub extern "C" fn alloc(size: usize) -> *mut u8 {
    let mut buf = Vec::<u8>::with_capacity(size.max(1));
    let ptr = buf.as_mut_ptr();
    std::mem::forget(buf);
    ptr
}

#[no_mangle]
pub unsafe extern "C" fn dealloc(ptr: *mut u8, size: usize) {
    if !ptr.is_null() {
        let _ = Vec::from_raw_parts(ptr, 0, size.max(1));
    }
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

fn verify_impl(ndjson: &[u8], target: &str) -> VerifyReport {
    let (lean_version, exporter, format_version) = parse_meta(ndjson);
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

    let (export_file, _skipped) = match parse_export_file(Cursor::new(ndjson), cfg) {
        Ok(x) => x,
        Err(e) => {
            return VerifyReport {
                ok: false,
                engine: "nanoda_lib 0.4.33 (wasm32)",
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
    let mut target_found = false;
    let mut target_is_proof = false;

    for (idx, (_name_ptr, declar)) in export_file.declars.iter().enumerate() {
        export_file.check_declar(declar);
        if (idx & 31) == 0 || idx + 1 == total {
            unsafe {
                on_progress((idx + 1) as u32, total as u32);
            }
        }
        let d_name =
            export_file.with_ctx(|ctx| format!("{:?}", ctx.debug_print(declar.info().name)));
        match declar {
            Declar::Axiom { .. } => axioms.push(d_name),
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
    let standard_axioms_only = axioms
        .iter()
        .all(|a| matches!(a.as_str(), "propext" | "Classical.choice" | "Quot.sound"));
    let ok = standard_axioms_only && (target.is_empty() || (target_found && target_is_proof));
    let error = if ok {
        None
    } else if !standard_axioms_only {
        Some(format!("non-standard axioms: {axioms:?}"))
    } else if !target_found {
        Some(format!("target declaration not found: {target}"))
    } else {
        Some(format!("target is not a proof: {target}"))
    };

    VerifyReport {
        ok,
        engine: "nanoda_lib 0.4.33 (wasm32)",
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

/// Verifies an exported Lean 4 NDJSON buffer and returns packed `(ptr << 32) | len` of UTF-8 JSON.
#[no_mangle]
pub unsafe extern "C" fn verify_ndjson(
    ndjson_ptr: *const u8,
    ndjson_len: usize,
    target_ptr: *const u8,
    target_len: usize,
) -> u64 {
    let ndjson = if ndjson_ptr.is_null() || ndjson_len == 0 {
        &[]
    } else {
        slice::from_raw_parts(ndjson_ptr, ndjson_len)
    };
    let target = if target_ptr.is_null() || target_len == 0 {
        ""
    } else {
        std::str::from_utf8(slice::from_raw_parts(target_ptr, target_len)).unwrap_or("")
    };

    let report = verify_impl(ndjson, target);
    let json = serde_json::to_vec(&report)
        .unwrap_or_else(|_| b"{\"ok\":false,\"error\":\"json_serialize\"}".to_vec());
    let len = json.len() as u64;
    let ptr = alloc(json.len());
    std::ptr::copy_nonoverlapping(json.as_ptr(), ptr, json.len());
    ((ptr as u32 as u64) << 32) | len
}
