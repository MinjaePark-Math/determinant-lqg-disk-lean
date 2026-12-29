# Proof guide

[Manuscript](../source/main.tex) · [Coverage by statement](PAPER_COVERAGE.md) · [Lean signatures](STATEMENTS.md) · [Definitions and conventions](CORRESPONDENCE.md)

A useful starting point is the distinction between the measures in the three main theorems. Theorem 1.4 weights an infinite measure on fields. Theorem 1.7 identifies when that measure arises by integrating over embeddings of disks. Theorem 1.8 starts with a probability law at a specified perimeter. Fixing the perimeter couples the harmonic coordinates, so the last argument needs a correction to the Gaussian change of measure.

| To check | Start here | Then unfold |
|---|---|---|
| Theorem 1.4 | [`spectral_disk_weighting`](../DiskDet/DiskAnomalyWeighting.lean#L795) | [`Conclusions`](../DiskDet/DiskFields.lean#L60) for the finite projections, centered law and convergence of integrals |
| Theorem 1.7 | [`Paper.criterion`](../DiskDet/PaperEmbedding.lean#L31) | [`quotient`](../DiskDet/PaperEmbedding.lean#L18) for the actual mixture and [`integral_haar`](../DiskDet/PaperHaar.lean#L26) for its normalization |
| Theorem 1.8 | [`adjusted_fixed`](../DiskDet/SpectralNormalization.lean#L66) and [`adjusted_change`](../DiskDet/SpectralNormalization.lean#L94) | [`adjusted_local`](../DiskDet/StripMovingGlobal.lean#L71) for the relation to the three-point disk |

## 1. From the spectrum to the field law

**Input A.** The proof starts with the [Dirichlet spectral series](../DiskDet/DirichletZeta.lean) and a [continuation at zero](../DiskDet/WaveBessel.lean#L522). The decisive computation is the heat expansion integrated along the conformal path from the flat metric to the prescribed metric. The [remainder estimate](../DiskDet/DiskAnomalyWeighting.lean#L609) gives a positive power of time after subtracting the area, perimeter and constant terms. The [determinant calculation](../DiskDet/DiskAnomalyWeighting.lean#L651) then gives

```math
\log \widetilde{\det}(\sigma)
 =-\tfrac16\mathcal E(\sigma)
  -\tfrac13 m_\partial(\sigma)
  -\tfrac12 m_\partial(\partial_n\sigma).
```

Here $\mathcal E$ includes $1/(2\pi)$ and $m_\partial$ is circle average. The normal derivative integrates to zero for the cutoffs in the paper. [`spectral_anomaly`](../DiskDet/DiskAnomalyWeighting.lean#L732) therefore discharges the determinant hypothesis in [`disk_weighting`](../DiskDet/DiskAnomaly.lean).

**Theorem 1.4.** Orthogonality makes the two quadratic terms sums of squares. [`factor_tilt`](../DiskDet/TwoCharge.lean#L47) changes the variances of the first $N$ bulk and $2M$ harmonic coordinates. The linear term in the harmonic constant changes the density of the remaining scalar to $e^{-(Q_1^\partial)^2u}\,du$. [Recovery from the field](../DiskDet/FullFieldRecovery.lean) lets one apply this calculation to the observed field itself. The [centered limit](../DiskDet/CenteredField.lean#L96) follows by controlling the tails of both series. For the infinite measure, [`integral_tendsto`](../DiskDet/FullField.lean#L189) uses bounded support and a scalar projection to control the integral over translations.

## 2. Identifying the disk

The paper cites two disk results in Appendix A. Lean proves their formal versions by comparing two constructions. The first uses the radial and lateral parts of a strip field. The second uses a free field with three boundary insertions. The comparison must retain the joint law of the field and its length measure, since the latter selects the chart.

1. **The strip process.** [Semicircle averages](../DiskDet/StripBrownian.lean) give a two-sided Brownian motion with increment variance $2|t-s|$. [Joint independence](../DiskDet/StripFullIndependent.lean) includes the lateral field and the band measures. Below two, centering the drifted radial process at its maximum gives [independent halves](../DiskDet/StripPeakIndependent.lean). The [conditioning limit](../DiskDet/StripMeanderLaw.lean) and the [identification in law](../DiskDet/StripRadialLaw.lean#L80) relate each half to the negative norm of a three-dimensional Brownian motion with drift.
2. **Input C in the fixed chart.** The [free-field critical limit](../DiskDet/CriticalSemicircle.lean#L28) controls length locally. [Stationarity on translated bands](../DiskDet/StripEachHalf.lean) and the [central moment estimate](../DiskDet/StripCentral.lean) control passage to the whole boundary. [`input_C`](../DiskDet/StripInputC.lean#L62) applies to any family satisfying the strip definitions. The file also constructs a convergent family. [Existence and uniqueness](../DiskDet/StripMovingExistence.lean#L75) cover every subcritical exponent.
3. **Input B after sampling marks.** Start with the [two-pole field and boundary law](../DiskDet/StripJointPoles.lean) and integrate one more point against length. In [`balance`](../DiskDet/StripMovingBalance.lean#L85), integrating a translated unit interval over strip time recovers the full perimeter. The extra factor of perimeter accounts for the change from $4/\beta^2-2$ in the three-insertion bias to $4/\beta^2-1$ in the strip bias. [Testing on the constant one](../DiskDet/StripMovingCancel.lean) cancels the normalizing factors. Resampling three fresh marks gives an [invariant test](../DiskDet/StripMovingStable.lean). [`marked_identification`](../DiskDet/StripMovingIdentification.lean#L75) identifies the selected law, and [`input_B`](../DiskDet/StripInputB.lean#L89) states the Gaussian formula after undoing the near-critical rescaling.
4. **Proposition 3.2 at two.** [Uniqueness of the weak limit](../DiskDet/StripMovingEndpoint.lean) identifies the selected critical disk. [`recover_parts`](../DiskDet/StripMovingSplit.lean#L54) yields the product of the Dirichlet GFF law with the law of the harmonic part and length. [`projections_ae`](../DiskDet/PaperSplit.lean#L55) gives almost sure convergence of the bulk projections. The [joint limit](../DiskDet/StripMovingSplit.lean#L78) includes the deterministic near-critical shift.

For Proposition 3.5, [Gaussian rotation](../DiskDet/StripMovingSupercritical.lean#L63) gives the supercritical law. The [two-mark comparison](../DiskDet/StripMovingSupercritical.lean#L51) uses only the prescribed unmarked critical marginal, since the initial marks are forgotten before choosing three fresh ones.

## 3. Why the embedding threshold is two

For $Q^\partial\ge 2$, choose the unique $0<\beta\le 2$ with $Q^\partial=2/\beta+\beta/2$. The [marked identity](../DiskDet/StripMovingMarkedEmbedding.lean#L71) keeps all three points. Forgetting them gives the unmarked identity with the same positive coefficient for each fixed Haar normalization. [`Paper.haar`](../DiskDet/PaperEmbedding.lean) proves uniqueness of the quotient measure.

Conversely a uniform embedding permits an invariant boundary mark. Suppose the boundary charge $b$ is less than two and choose $b<a<2$. The proof of [`boundary_threshold`](../DiskDet/MarkedRadialTranslation.lean#L111) restricts to positive additive constant and normalizes to a probability measure. Invariance forces a concentration estimate for the mark. The truncated one- and two-point estimates in [`no_concentration`](../DiskDet/MarkedRadialTranslation.lean#L69) contradict it. This argument does not require convergence of a chaos approximation.

## 4. What survives determinant weighting at fixed perimeter

At fixed boundary charge the [bulk coupling](../DiskDet/DiskCoupling.lean) replaces finitely many Gaussian coordinates while leaving length unchanged. This gives joint convergence.

**Corollary 4.4.** When is that limit a standard disk? [Divide the length measure by the perimeter](../DiskDet/PaperGeometry.lean#L61). Proposition 4.3 gives its almost sure dimension $1-\beta^2/4$, which identifies $\beta$ on $(0,2]$. A standard disk at the target bulk charge must therefore have this same exponent. Conversely, if $Q_\beta=\max\{Q_1,2\}$, the retained exponent itself gives the standard law. [`standard_limit`](../DiskDet/PaperGeometry.lean#L91) proves both directions for the joint law.

When the boundary charge changes, [`PaperModes`](../DiskDet/PaperModes.lean) supplies the translation identity, positive density $Z_{\beta,M}$, conditional high-mode bound and tail estimate. [`modeWeight`](../DiskDet/ModeAnomaly.lean#L35) combines the determinant powers with the mark factor and density ratio. The [normalization](../DiskDet/PaperNormalization.lean#L20) gives the mass of the weight. After division, the retained modes have exactly the target law. The tails vanish as both cutoffs grow at arbitrary relative rates.

[Proposition 4.11](../DiskDet/PaperReadout.lean#L25) recovers $e^{-s_\beta\mathfrak c}\nu_{\beta,L}$ from the centered harmonic field. For fixed $L>0$ and $\beta$, the total mass determines $\mathfrak c$. The [two measurable functions](../DiskDet/FamilyModeReadout.lean#L80) recover the constant and the normalized measure. Multiplying that measure by $L$ restores $\nu_{\beta,L}$.

Section 4.3 then considers two choices of boundary measure.

- [Corollary 4.12](../DiskDet/EndpointLimits.lean#L27) predicts the target constant and measure from low modes, using the [harmonic readout](../DiskDet/PaperReadout.lean#L25). The reconstructed pair converges to the target disk.
- [Proposition 4.13](../DiskDet/EndpointLimits.lean#L48) retains the original measure. For different exponents every subsequential limit has the target centered field marginal but is singular to the target joint law. The [full-mass dimension](../DiskDet/PaperGeometry.lean) distinguishes the boundary laws. The limit argument uses recovery from the centered field, since singularity at finite cutoffs alone would not justify singularity in the limit.
