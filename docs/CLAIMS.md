# Graded claims

Strong words such as “verified”, “silicon” or “real hardware” can promise more than a proof gives. This table lists every place where these documents use one, says what kind of evidence stands behind it, and links to that evidence. `docs_gate.py` in [`physproof-live`](https://github.com/mischa-thisness/physproof-live) fails when such a word appears without a row here, or when a row no longer matches the text.

| Grade | Meaning |
| :--- | :--- |
| proved | A Lean theorem says it, and the kernel accepts the proof |
| model only | Proved about a Lean model. The paragraph has to say so |
| tested | Checked on examples, not proved |
| simulated | Seen in a simulator |
| measured | A number read from a tool or an experiment |
| planned | Not done yet |
| not claimed | The text names the claim in order to rule it out |

## Claims in use

| Phrase | Grade | Evidence |
| :--- | :--- | :--- |

No phrase in this repository needs a row today. The table [What Is Proved, and About What](../README.md#what-is-proved-and-about-what) is the reference for every sentence about chips, kernels and firmware.
