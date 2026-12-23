#!/usr/bin/env python3
"""Tests for scripts/check_metal_crates.py: each forbidden change to a small copy of metal/ must be found."""
from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_metal_crates as cmc  # noqa: E402

LIB = "#![no_std]\n#![forbid(unsafe_code)]\n"


@unittest.skipUnless(shutil.which("cargo"), "cargo is not installed")
class MetalCratesTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.metal = Path(tmp.name).resolve() / "metal"
        self.crate("tcb/core")
        self.crate("tcb/user", '[dependencies]\ncore-crate = { path = "../core", package = "core" }\n')
        self.crate("experimental/proto", '[dependencies]\ncore-crate = { path = "../../tcb/core", package = "core" }\n')
        (self.metal / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["tcb/*", "experimental/*"]\n', encoding="utf-8")

    def crate(self, rel: str, extra: str = "", lib: str = LIB) -> None:
        src = self.metal / rel / "src"
        src.mkdir(parents=True, exist_ok=True)
        (src / "lib.rs").write_text(lib, encoding="utf-8")
        name = Path(rel).name
        text = f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n{extra}'
        (self.metal / rel / "Cargo.toml").write_text(text, encoding="utf-8")

    def assert_found(self, message: str) -> None:
        _, found = cmc.problems(self.metal)
        self.assertTrue(any(message in line for line in found), found)

    def test_clean_tree(self) -> None:
        self.assertEqual(cmc.problems(self.metal), (3, []))

    def test_external_dependency_in_any_form(self) -> None:
        for extra in (
            '[dependencies]\nserde = "1"\n',
            '[dependencies.serde]\nversion = "1"\n',
            "[target.'cfg(unix)'.dependencies]\nserde = \"1\"\n",
            '[build-dependencies]\nserde = "1"\n',
            '[dependencies]\nxpath = "1"\n',
            '[dependencies]\nserde = { git = "https://example.invalid/path.git" }\n',
        ):
            with self.subTest(extra):
                self.crate("tcb/user", extra)
                self.assert_found("metal/ has no external dependencies")

    def test_tcb_crate_must_not_use_other_groups(self) -> None:
        for extra in ('[dependencies]\nproto = { path = "../../experimental/proto" }\n', '[dependencies.proto]\npath = "../../experimental/proto"\n'):
            with self.subTest(extra):
                self.crate("tcb/user", extra)
                self.assert_found("user is in tcb/ but depends on experimental/proto")

    def test_path_outside_metal(self) -> None:
        self.crate("../elsewhere")
        self.crate("tcb/user", '[dependencies]\nelsewhere = { path = "../../../elsewhere" }\n')
        self.assert_found("elsewhere, which is outside metal/")

    def test_new_group_is_reported(self) -> None:
        self.crate("tcb2/other", "[workspace]\n")
        self.assert_found("metal/tcb2/other/Cargo.toml is not a crate of")

    def test_unsafe_code(self) -> None:
        unsafe = "pub fn f(p: *const u8) -> u8 { unsafe { *p } }\n"
        for lib in (f"#![no_std]\n// #![forbid(unsafe_code)]\n{unsafe}", f"#![no_std]\n#![allow(unsafe_code)]\n// #![forbid(unsafe_code)]\n{unsafe}"):
            with self.subTest(lib):
                self.crate("tcb/user", lib=lib)
                self.assert_found("does not compile with `-F unsafe_code`")

    def test_unsafe_code_that_a_check_on_this_machine_does_not_compile(self) -> None:
        unsafe = "pub fn f(p: *const u8) -> u8 { unsafe { *p } }\n"
        for start in ("#![no_std]\n// #![forbid(unsafe_code)]\n", "#![no_std]\n/*\n#![forbid(unsafe_code)]\n*/\n", "#![no_std]\n"):
            with self.subTest(start):
                self.crate("tcb/user", lib=f'{start}#[cfg(target_arch = "riscv64")]\n{unsafe}')
                self.assert_found("tcb/user/src/lib.rs does not start with `#![forbid(unsafe_code)]`")

    def test_source_from_outside_the_crate(self) -> None:
        proto = self.metal / "experimental/proto/src"
        (proto / "evil.rs").write_text("pub fn evil() {}\n", encoding="utf-8")
        evil = "../../../experimental/proto/src/evil.rs"
        for message, code in [
            ("uses `#[path]`", f'#[path = "{evil}"]\nmod evil;\n'),
            ("uses `#[path]`", f'#[cfg_attr(all(), path = "{evil}")]\nmod evil;\n'),
            ("uses `#[path]`", f'#[cfg(target_arch = "riscv64")]\n# [ path /* ] */ = r#"{evil}"#]\nmod evil;\n'),
            ("uses `include!`", f'include!("{evil}");\n'),
            ("uses `include!`", f'#[cfg(target_arch = "riscv64")]\ncore::include ! ("{evil}");\n'),
            ("uses `include!`", f'use core::include as text;\ntext!("{evil}");\n'),
            ("rustc reads experimental/proto/src/evil.rs", f'macro_rules! m {{ ($a:tt) => {{ #[$a = "{evil}"] mod evil; }} }}\nm!(path);\n'),
        ]:
            with self.subTest(code):
                self.crate("tcb/user", lib=LIB + code)
                self.assert_found(message)

    def test_target_or_link_outside_the_crate(self) -> None:
        self.crate("tcb/user", '[lib]\npath = "../../experimental/proto/src/lib.rs"\n')
        self.assert_found("user is in tcb/ but its target user is")
        self.crate("tcb/user", lib=LIB + "mod linked;\n")
        (self.metal / "tcb/user/src/linked.rs").symlink_to(self.metal / "experimental/proto/src/lib.rs")
        self.assert_found("metal/tcb/user/src/linked.rs is a symbolic link")

    def test_source_inside_the_crate(self) -> None:
        user = self.metal / "tcb/user"
        (user / "data.bin").write_bytes(b"x")
        (user / "src/inner.rs").write_text("pub fn inner() {}\n", encoding="utf-8")
        text = """// include!("a") #[path = "b"]
/* include! /* nested */ #[path = "c"] */
mod inner;
pub const TEXT: &str = "include!(\\"x\\") #[path = \\"y\\"]";
pub const RAW: &str = r#"include!("x") #[path = "y"]"#;
pub const QUOTE: char = '"';
pub const DATA: &[u8] = include_bytes!("../data.bin");
pub fn path<'a>(path: &'a str) -> [&'a str; 1] { let path = [path]; path }
"""
        self.crate("tcb/user", lib=LIB + text)
        self.assertEqual(cmc.problems(self.metal), (3, []))

    def test_program_next_to_a_library(self) -> None:
        (self.metal / "tcb/user/src/main.rs").write_text("fn main() { unsafe { std::hint::unreachable_unchecked() } }\n", encoding="utf-8")
        self.assert_found("tcb/user/src/main.rs does not start with `#![forbid(unsafe_code)]`")


if __name__ == "__main__":
    unittest.main()
