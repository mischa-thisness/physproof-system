# Security

## What to report privately

- A way to make the Lean kernel, `nanoda_lib` or one of the gates in `scripts/` accept a false proof
- A bare-metal image or certificate that the verifiers in `metal/tcb/` accept although it breaks the memory rules
- A way to forge the authentication of `vm-pcbm-auth`
- A leaked secret or personal detail

Use **Report a vulnerability** on the [Security tab](https://github.com/mischa-thisness/physproof-system/security). If that button is not there, open an issue that says only that you have a private report, without the details.

A bug in Lean itself or in `nanoda_lib` should also go to its own maintainers: [Lean 4](https://github.com/leanprover/lean4/security), [`nanoda_lib`](https://github.com/ammkrn/nanoda_lib).

The table [What Is Proved, and About What](README.md#what-is-proved-and-about-what) says what the proofs do not cover. A manufactured chip or a board that behaves differently from the Lean model is not a vulnerability here, but please tell us in the open.

## What to report in the open

A claim that is wrong or overstated is not a secret. Please use the [refutation page](https://github.com/mischa-thisness/PhysProof/blob/main/docs/REFUTE.md).

## Which version

Only the newest commit on `main` is maintained. Name the commit that you tested.
