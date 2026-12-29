# From the paper to the Lean definitions

[Manuscript](../source/main.tex) · [Coverage by statement](PAPER_COVERAGE.md) · [Lean signatures](STATEMENTS.md) · [Proof guide](PROOF_GUIDE.md)

The same random disk occurs in several spaces. The paper starts from a field modulo changes of coordinates, chooses a chart using the length measure, then uses a global Sobolev space for determinant weighting. The key equalities between these descriptions are [`disk_split`](../DiskDet/StripMovingEndpoint.lean#L74), [`adjusted_local` and `ordinary_at_length`](../DiskDet/StripMovingGlobal.lean#L71). They identify laws, so the random variables on the two sides can live on different sample spaces.

Names below are relative to `DiskDet`. The links point to definitions or theorems that specify their meaning. The [printed signatures](STATEMENTS.md) give the full names and hypotheses of the principal results.

## Fields and projections

| Paper | Lean representation |
|---|---|
| $H_0^1(\mathbb D)$ and its dual $H^{-1}(\mathbb D)$ | [`Sobolev.H0`](../DiskDet/SobolevDisk.lean#L118) is the completion in the Dirichlet norm, realized by gradients. Riesz representation lets a vector in this space also encode a distribution. [`readTest`](../DiskDet/SobolevProbes.lean#L52) evaluates that distribution against a test function. |
| $H^{-1}_{\mathrm{loc}}(\mathbb D)$ | [`LocalDual`](../DiskDet/LocalDual.lean#L94) consists of compatible restrictions on an exhaustion by disks. `localCode` sends a global distribution to its restrictions. [`Cutoff.tendsto_iff`](../DiskDet/LocalCutoffTopology.lean#L52) characterizes convergence by the global norm after every smooth compactly supported cutoff. |
| $G$ and the independent harmonic field $\overline H$ with $\overline H(0)=0$ | [`freeBulk` and `freeHarmonic`](../DiskDet/FreeField.lean#L85) use the two coordinates of a Gaussian product space. [`weak_boundary_split`](../DiskDet/NeumannSplit.lean#L91) identifies their sum with the pinned free-boundary GFF and computes the covariance of the harmonic values. |
| Bulk projection $\Pi_N$ | A [`SmoothBasis`](../DiskDet/DiskFields.lean#L17) has orthonormal, total image in the Dirichlet space. For a basis test $e$, [`coefficient`](../DiskDet/SobolevProbes.lean#L59) pairs the distribution with $-\Delta e/(2\pi)$. This kills every weakly harmonic summand. |
| Harmonic projection through degree $M$ | [`HarmonicMass.mode`](../DiskDet/HarmonicMass.lean#L19) uses $\sqrt{2/n}$ times the real and imaginary parts of $z^n$ at indices $2n-2,2n-1$. Thus `2*M` counts the real coordinates. The constant is separate. |

The [infinite field measure](../source/main.tex#L246) is [`Sobolev.diskLaw B p b`](../DiskDet/DiskFields.lean#L29). Here `p` denotes $Q$ and `b` denotes $Q^\partial$. Its field is $W=G/Q+\overline H/Q^\partial+u$, with [constant measure](../DiskDet/TwoCharge.lean#L17) $e^{-(Q^\partial)^2u}\,du$. The [σ-finiteness argument](../DiskDet/DiskOrbit.lean#L67) in [Lemma 2.5](../source/main.tex#L532) applies for all positive bulk and boundary charges. The centered law is a probability measure. Centering removes the value at zero of the **harmonic part**. This operation requires no pointwise value of the GFF.

## Two uses of the determinant

[`IsDeterminant`](../DiskDet/WaveBessel.lean#L522) specifies a positive $d$ with $\log d=-\zeta'(0)$ for a continuation of the Dirichlet spectral series. [`IsRelativeDeterminant`](../DiskDet/WaveBessel.lean#L587) takes the determinant of the conformal metric divided by the flat determinant. The proof of [`spectral_ratio_spec`](../DiskDet/DiskAnomalyWeighting.lean#L713) identifies `spectralRatio` with this quotient for smooth conformal factors. The energy formula follows from that identification.

- In [Theorem 1.4](../source/main.tex#L300), [`diskWeight`](../DiskDet/DiskAnomaly.lean#L123) uses `p,q` for the initial and final bulk charges and `b,d` for the boundary charges. The powers in the paper are $3(q^2-p^2)$ and $3(d^2-b^2)$. The boundary cutoff includes $u$.
- In [Theorem 1.8](../source/main.tex#L414), [`spectralWeight`](../DiskDet/SpectralFamily.lean#L48) uses the boundary **exponents** `a,b`. Each gives a boundary charge $Q^\partial=Q_\beta=2/\beta+\beta/2$. The [harmonic cutoff](../DiskDet/ModeAnomaly.lean#L35) omits $u$. The correction includes the three evaluations at the cube roots of unity and the ratio of the two [perimeter expectations](../DiskDet/TranslationDensity.lean#L189).

The density $Z_{\beta,M}$ in [Definition 4.7](../source/main.tex#L1015) compares the harmonic projection at unit perimeter with the shifted Gaussian projection. [`projected_density`](../DiskDet/PaperModes.lean#L35) gives this change of measure. In [Lemma 4.5](../source/main.tex#L958), [`field_marked_projections`](../DiskDet/DiskInsertionField.lean#L174) uses the equal-charge field law from [Definition 1.2](../source/main.tex#L246).

## Length conventions and the strip

Three operations on the boundary measure play distinct roles.

1. **Regularization.** [`lengthLimit`](../DiskDet/SemicircleNormalized.lean#L47) converts the radial circle measure to the semicircle convention by the deterministic [`lengthFactor`](../DiskDet/SemicircleCharge.lean#L74). [`criticalLength`](../DiskDet/CriticalSemicircle.lean#L24) uses the same conversion at two. The critical normalization is fixed by the limit in probability of $K_\beta\nu_\beta^{\mathrm{GFF}}$ with $K_\beta=1/[2(2-\beta)]$.
2. **Normalization to unit perimeter.** For raw mass $\ell$, divide the measure by $\ell$ and subtract $(2/\beta)\log\ell$ from the Liouville field. Multiplying raw length by $k>0$ leaves the normalized measure unchanged and shifts the field by $-(2/\beta)\log k$. [`ordinary_rescaled`](../DiskDet/StripMovingOrdinary.lean#L75) relates the ordinary disk to the original near-critical convention, which includes $K_\beta$ before taking the logarithm.
3. **Prescribing perimeter $L>0$.** Starting from the unit harmonic pair $(H_\beta,\nu_\beta)$, [`background`](../DiskDet/DiskPerimeter.lean#L47) and [`qDisk`](../DiskDet/DiskPerimeter.lean#L79) give

```math
\left(\frac{G}{Q}+
 \frac{H_\beta+(2/\beta)\log L}{Q_\beta},
 \ L\nu_\beta\right).
```

For [Corollary 4.4](../source/main.tex#L926), [`standard_limit`](../DiskDet/PaperGeometry.lean#L91) tests equality of this joint law with a disk at the same perimeter and bulk charge $q$ whose boundary exponent $b$ satisfies $2/b+b/2=\max\{q,2\}$. The proof works for any retained exponent $0<\beta\le 2$. The paper specializes to $Q_\beta=\max\{Q_0,2\}$ at the start.

For [Input C](../source/main.tex#L1402), [`SubcriticalDisk` and `CriticalDisk`](../DiskDet/StripOriginalRecipe.lean) specify the original laws in the [fixed chart](../DiskDet/StripOriginalChart.lean#L33) $z\mapsto\log(i(1+z)/(1-z))$. Below two, the radial halves are independent copies of Brownian motion of variance $2t$ with drift $-(Q_\beta-\beta)$ conditioned to remain nonpositive. [`Conditioned`](../DiskDet/StripIndependentHalves.lean#L49) makes conditioning from zero precise by taking a weak limit with the sign constraint imposed at all nonnegative grid times $k/(n+1)$. At two the radial halves are negative norms of three independent Brownian coordinates with the same variance.

[`LowChaos` and `HighChaos`](../DiskDet/StripOriginalVersions.lean#L65) specify lengths locally on bounded bands. The subcritical prescription multiplies the free semicircle approximants by the exponential of the continuous boundary correction. The critical prescription takes a local rescaled limit. [Uniqueness](../DiskDet/StripOriginalGlue.lean) uses zero mass at the poles. A comparison to a separate derivative-martingale regularization lies outside these statements.

## Charts, marks and biases

[`Surface`](../DiskDet/CircleProcessLaw.lean#L231) is the quotient of local Weyl fields under $W^\psi=W\circ\psi+\log|\psi'|$. [`Uniform`](../DiskDet/UniformEmbeddingLift.lean#L29) integrates along the group orbit as in [Definition 1.6](../source/main.tex#L354). Left invariance makes [the orbit measure independent of the representative](../DiskDet/UniformEmbeddingLift.lean#L42). The [three-point chart](../source/main.tex#L664) keeps the first of three independent length samples, puts the other two in counterclockwise order, and sends the ordered triple to the [fixed target](../DiskDet/MarkedTarget.lean#L47). [`threePoint`](../DiskDet/StripMovingEndpoint.lean#L70) is the resulting law. The marks select the chart using the same measure that is transported with the field.

The exponent of a perimeter bias depends on which random object is being weighted.

| Construction | Factor before normalization |
|---|---|
| [Strip recipe](../DiskDet/StripOriginalRecipe.lean) for the unmarked unit disk | The total rescaled length to the power $4/\beta^2-1$. |
| [Three insertions](../DiskDet/SemicircleMarks.lean#L25) for Input B | The mass of $\lvert1-z^3\rvert^{-\beta^2/2}\nu_\beta^{\mathrm{GFF}}$ to the power $4/\beta^2-2$, for $0<\beta<2$. |
| [Uniform embedding](../DiskDet/PaperHaar.lean) | The perimeter measure $L^{-1-2Q_\beta/\beta}\,dL=L^{-2-4/\beta^2}\,dL$, up to a positive factor depending on $\beta$ and the choice of Haar measure. |

The [proof guide](PROOF_GUIDE.md) explains the change of one power between the first two rows. Lean checks the comparisons between the precise constructions above. Matching these definitions to the prose of the paper and its references remains a mathematical judgment.
