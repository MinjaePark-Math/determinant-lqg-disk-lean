# Determinant weighting of a Liouville quantum disk, formalized in Lean 4

This repository contains machine-checked proofs for

> Minjae Park, **[Determinant weighting of a Liouville quantum disk](paper/main.pdf)**.

<!-- arXiv: to be added. -->

The PDF contains the paper and a six-page proof guide. Select a teal **Lean** label in the margin to jump to the corresponding proof outline. Each outline links back to the statement. To read the formal version, start with the [paper-to-Lean table](formalization/PAPER_COVERAGE.md) or the [signatures printed by Lean](formalization/STATEMENTS.md).

Can one pass from one matter central charge to another by weighting the field by a power of a Laplacian determinant? On the unit disk, the bulk and the boundary can have different background charges. Separating them lets us make this change even when the bulk is supercritical.

## Main results

**Changing the field law (Theorem 1.4).** Write the Weyl field as $`W=\mathfrak d+\overline{\mathfrak h}+\mathfrak c`$, the sum of a zero-boundary field, a harmonic field vanishing at the origin and a constant. Retain $`N`$ bulk coordinates and the harmonic modes through degree $`M`$. Write $`D(\sigma)`$ for the ratio of the zeta-regularized Dirichlet Laplacian determinants in the metric $`e^{2\sigma}|dz|^2`$ and the Euclidean metric.

To change the charges from $`(Q_0,Q_0^\partial)`$ to $`(Q_1,Q_1^\partial)`$, multiply the field measure by

```math
\left(\frac{Q_1}{Q_0}\right)^N
\left(\frac{Q_1^\partial}{Q_0^\partial}\right)^{2M}
D(\mathfrak d_N)^{p}\,
D(\mathfrak h_M+\mathfrak c)^{p_\partial},
```

where $`p=3(Q_1^2-Q_0^2)`$ and $`p_\partial=3\big((Q_1^\partial)^2-(Q_0^\partial)^2\big)`$.

At each cutoff the retained coordinates and the constant already have the target law. As both cutoffs tend to infinity at arbitrary relative rates, the centered probability laws converge weakly in $`H^{-1}(\mathbb D)`$. The full infinite measures converge against bounded continuous functions of bounded support. See [`spectral_disk_weighting`](DiskDet/DiskAnomalyWeighting.lean#L795) and the [spectral anomaly formula](DiskDet/DiskAnomalyWeighting.lean#L732).

**Uniform embeddings (Theorem 1.7).** For any positive bulk charge, the field law is a uniform embedding of a σ-finite measure on quantum disks exactly when $`Q^\partial\ge 2`$. Equivalently, one can couple the field with a boundary mark so that the joint measure is invariant under disk automorphisms. For $`Q^\partial=2/\beta+\beta/2`$ with $`0<\beta\le 2`$, the disk measure is obtained, up to a constant, by integrating the perimeter-$`L`$ laws against

```math
L^{-2-4/\beta^2}\,dL.
```

See the [embedding criterion](DiskDet/PaperEmbedding.lean#L31) and the [identification of the disk law](DiskDet/StripMovingGlobal.lean#L71).

**Fixed perimeter (Theorem 1.8).** If the boundary charge stays fixed, the bulk determinant weight preserves the boundary length law at every cutoff. The field and the boundary measure converge jointly. If the boundary charge changes, the determinant weight needs corrections for the three marks and the perimeter. The centered field then converges to the target centered field. The distinction between [recovering the new length measure](DiskDet/EndpointLimits.lean#L27) and [keeping the original one](DiskDet/EndpointLimits.lean#L48) matters for joint convergence. See [`adjusted_fixed`](DiskDet/SpectralNormalization.lean#L66) and [`adjusted_change`](DiskDet/SpectralNormalization.lean#L94).

[Corollary 4.4](DiskDet/PaperGeometry.lean#L91) gives a criterion for a standard initial disk. After changing only the bulk charge, the limit is standard exactly when $`\max\{Q_1,2\}=Q_\beta`$. The dimension of the normalized boundary measure determines the retained boundary charge $`Q_\beta=2/\beta+\beta/2`$.

## Reading the formalization

| Start here | What it contains |
|---|---|
| [Proof guide](formalization/PROOF_GUIDE.md) | How the arguments for the three main theorems fit together |
| [Correspondence](formalization/CORRESPONDENCE.md) | The spaces, probability laws and conventions used in Lean |
| [Coverage](formalization/PAPER_COVERAGE.md) and [cited inputs](formalization/CITED_INPUTS.md) | Links for 26 numbered results and three supporting inputs, including proofs of Inputs A–C |
| [DiskDet.lean](DiskDet.lean) and [DiskDet/](DiskDet/) | The root import and the proof modules |
| [paper/](paper/) and [source/](source/) | The annotated PDF, reproduction instructions and [manuscript source](source/main.tex) |
| [Release evidence](release/README.md) | The [theorem index](release/theorem-source-index.json), kernel types, axiom dependencies and checksums |

Lean checks the formal statements and their proofs. Assessing whether the definitions and hypotheses express the intended mathematics of the paper requires human review. The [proof policy](PROOF_POLICY.md) explains the scope of the checks.

## Build and check

Install Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan). From the repository root run

```sh
lake exe cache get
python verify.py
python scripts/check_release.py
```

The verifier uses Lean 4.24.0 and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. It builds the 956 proof modules and their root in a fresh directory, then compares all 30,019 declarations with the saved types and axiom dependencies. The 16,957 theorem declarations include auxiliary results generated by Lean. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The full build can take considerable time. Use `python verify.py --jobs 1` to reduce peak memory use. The final command is also a quick, Python-only check of the packaged files. For interactive development, use `lake build` to keep the compiled modules.

## Author and citation

Please cite Minjae Park, *Determinant weighting of a Liouville quantum disk*, and include the repository revision if you use the formalization. The paper includes the author's AI disclosure. The Lean development and verification materials were prepared with AI assistance.

The original code is [MIT licensed](LICENSE). The [notices](NOTICE.md) describe the manuscript, figure and dependency rights.
