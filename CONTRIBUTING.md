# Contributing

The most useful contribution is to break a claim: see [Refute me](https://github.com/mischa-thisness/PhysProof/blob/main/docs/REFUTE.md).

For a change to this repository:

1. **Read the rules.** [AGENTS.md](AGENTS.md) lists them, and they hold for people and for AI agents.
2. **Run the gates.** `python scripts/check.py` runs what CI runs, as far as your machine has the tools. `python scripts/check_trust_surface.py --self-test` needs only Python.
3. **Keep the documents true.** After a change to a figure or a shared text, run `python ../physproof-live/scripts/docs_gate.py write`, and then `check`. Figures come from [docs/facts.json](docs/facts.json), strong words need a row in [docs/CLAIMS.md](docs/CLAIMS.md), and texts between `shared:` marks are edited in `physproof-live/docs/shared/`.
4. **Say where code comes from.** Third-party code and tools get an entry in [NOTICE.md](NOTICE.md). The core packages take no outside dependency.
5. **Name the authors.** If an AI model wrote part of the change, say so in the commit, for example with a `Co-Authored-By` line.

The code is under the [MIT licence](LICENSE). By contributing, you agree to that for your work.
