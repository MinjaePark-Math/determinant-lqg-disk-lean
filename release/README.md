# Verification evidence

Use [the paper table](../formalization/PAPER_COVERAGE.md) to look up a specific statement. For a declaration outside that table, search the [source index](theorem-source-index.json) for its qualified Lean name. The repository-relative file and line identify its source.

| File | Contents |
|---|---|
| [verification.json](verification.json) | Lean and dependency revisions, audit inputs, source digests and declaration counts |
| [import-graph.json](import-graph.json) | Direct project imports of each module, starting at `DiskDet` |
| [theorem-source-index.json](theorem-source-index.json) | 8,593 named source theorems with source locations, type digests and axiom sets |
| [kernel-types.json.gz](kernel-types.json.gz) | Complete type inventory of all 30,017 declarations, including auxiliary declarations |
| [Named checks](../formalization/main-results.txt) | Lean's axiom reports for the 376 declarations in [MainResults.lean](../scripts/MainResults.lean) |
| [Kernel replay](../formalization/kernel-replay.txt) | Project and script digests, progress and counts for the additional replay |
| [SHA256SUMS](SHA256SUMS) | SHA-256 hashes of the distributed proofs, evidence, manuscript, scripts, workflow and related documentation |

## Reading the inventory

The compressed file contains a JSON array ordered by declaration name. Each entry includes a readable type, the structural representation of the kernel expression, universe parameters, module, kind and transitive axiom set. To examine one entry in Python from the repository root, run

```python
from verify import REPORT, read_rows

name = "DiskDet.Sobolev.DirichletHeat.spectral_disk_weighting"
row = next(r for r in read_rows(REPORT / "kernel-types.json.gz") if r["name"] == name)
print(row["readable_type"])
print(row["axioms"])
```

The representation `lean-expr-dag-v1` stores shared subexpressions once. The last node is the root. The digest uses sorted JSON keys, UTF-8 encoding and compact separators. The verifier compares the expression structure directly, so a change in pretty-printing alone does not affect the result. [check_type_encoding.lean](../scripts/check_type_encoding.lean) independently traverses each saved type against the compiled declaration.

## Reproducing the checks

From the repository root, `python scripts/check_release.py` checks integrity and correspondence within the saved package. It uses the Python standard library. The checksum inventory omits its own file and the top-level README so that the preprint citation can be updated separately. The checker still checks local links in that README.

To compile from source and compare the resulting types and dependencies, run `lake exe cache get` and `python verify.py`. The [proof policy](../PROOF_POLICY.md) gives commands for the additional kernel replay and explains its two runtime exclusions. The checksums help detect changes within this snapshot. For provenance, also identify the Git revision from which it was obtained.
