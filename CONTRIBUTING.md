# Contributing

Install Git, Python 3.10 or later and elan. Run `lake exe cache get` and `lake build` at the repository root. A focused build such as `lake build DiskDet.PaperEmbedding` is useful while editing a proof.

## Mathematical changes

Please identify the paper label and the relevant statements in your change description. Explain any change to a hypothesis, convention or conclusion. Keep the [root module](DiskDet.lean) complete and follow the [proof policy](PROOF_POLICY.md). Include the formal statements, definitions and intermediate results needed to read the proof.

## Checking a release

- Run `python verify.py` to compile from scratch and compare all declarations. The default is two concurrent Lean processes. A larger `--jobs` value needs additional memory.
- Run `python scripts/check_release.py` to compare the saved evidence, manuscript, proof links and checksums. This step needs only the Python standard library.
- For a verified proof revision, run `python verify.py --record` and inspect the differences in [release/](release/). Regeneration replaces the saved evidence. Review significant changes in the Lean types and hypotheses.
- Review the [statement ledger](formalization/coverage.json) and [coverage table](formalization/PAPER_COVERAGE.md) together. Rebuild the persistent library with `lake build` before exporting signatures with `lake env python scripts/paper_statements.py`. Repeat the [named checks and kernel replay](PROOF_POLICY.md) and refresh their logs and identifying hashes.
- When the manuscript, ledger or annotations change, follow the [paper instructions](paper/README.md). Check the numbering and both directions of the PDF links.
- After reviewing the release files, update [SHA256SUMS](release/SHA256SUMS) with `python scripts/check_release.py --write-checksums`. Run the checker again without that option.

A citation-only change to the top-level README requires no regeneration of proof evidence. Please keep the repository links working.
