# From the paper to Lean

[Annotated paper](../paper/main.pdf) · [Lean signatures](STATEMENTS.md) · [Proof guide](PROOF_GUIDE.md) · [Definitions and conventions](CORRESPONDENCE.md)

Each row links the paper statement to one or more Lean declarations. The first link in the last column is a starting point. A proof can use several declarations, for example to identify a disk law and then prove a limit for that law. All 26 numbered results and the three mathematical inputs are checked for the stated formal definitions. The correspondence with the prose is a mathematical judgment.

| Statement | Topic | Lean declarations |
|---|---|---|
| [Theorem 1.4](../source/main.tex#L300) | Two charges and the full field | [`spectral_disk_weighting`](../DiskDet/DiskAnomalyWeighting.lean#L795)<br>[`has_smooth_basis`](../DiskDet/DiskFields.lean#L22)<br>[`spectral_cutoff_log`](../DiskDet/DiskAnomalyWeighting.lean#L759) |
| [Theorem 1.7](../source/main.tex#L378) | When a uniform embedding exists | [`criterion`](../DiskDet/PaperEmbedding.lean#L31)<br>[`haar`](../DiskDet/PaperEmbedding.lean#L22)<br>[`integral_haar`](../DiskDet/PaperHaar.lean#L26)<br>[`adjusted_local`](../DiskDet/StripMovingGlobal.lean#L71) |
| [Theorem 1.8](../source/main.tex#L414) | Weighting a disk of fixed perimeter | [`adjusted_fixed`](../DiskDet/SpectralNormalization.lean#L66)<br>[`adjusted_change`](../DiskDet/SpectralNormalization.lean#L94)<br>[`ordinary_at_length`](../DiskDet/StripMovingGlobal.lean#L87) |
| [Proposition 2.2](../source/main.tex#L456) | Splitting the free-boundary field | [`weak_boundary_split`](../DiskDet/NeumannSplit.lean#L91)<br>[`weakLaw_independent`](../DiskDet/NeumannSplit.lean#L86)<br>[`weakBasis_nonempty`](../DiskDet/NeumannSplit.lean#L33) |
| [Proposition 2.3](../source/main.tex#L479) | Conformal invariance | [`conformal_invariance`](../DiskDet/ConformalInvariance.lean#L59) |
| [Lemma 2.5](../source/main.tex#L532) | Reading the field and proving sigma-finiteness | [`projection_recovery`](../DiskDet/SobolevRecovery.lean#L133)<br>[`projection_recovery_points`](../DiskDet/SobolevRecovery.lean#L302)<br>[`disk_sigma`](../DiskDet/DiskOrbit.lean#L67) |
| [Input A](../source/main.tex#L575) | Polyakov–Alvarez formula | [`spectral_anomaly`](../DiskDet/DiskAnomalyWeighting.lean#L732)<br>[`spectral_ratio_spec`](../DiskDet/DiskAnomalyWeighting.lean#L713)<br>[`spectral_ratio_log`](../DiskDet/DiskAnomalyWeighting.lean#L717) |
| [Proposition 3.2](../source/main.tex#L690) | Independence in the three-point chart | [`disk_split`](../DiskDet/StripMovingEndpoint.lean#L74)<br>[`recover_parts`](../DiskDet/StripMovingSplit.lean#L54)<br>[`projections_ae`](../DiskDet/PaperSplit.lean#L55)<br>[`harmonic_part`](../DiskDet/StripMovingSplit.lean#L51)<br>[`joint_limit`](../DiskDet/StripMovingSplit.lean#L78) |
| [Proposition 3.5](../source/main.tex#L745) | The standard supercritical family | [`supercritical_rotation`](../DiskDet/StripMovingSupercritical.lean#L63)<br>[`supercritical_law`](../DiskDet/StripMovingSupercritical.lean#L51)<br>[`supercritical_two_marks`](../DiskDet/PaperSplit.lean#L62) |
| [Proposition 3.6](../source/main.tex#L777) | The uniform perimeter formula | [`integral_haar`](../DiskDet/PaperHaar.lean#L26)<br>[`perimeter_common`](../DiskDet/PaperLength.lean#L27) |
| [Proposition 4.1](../source/main.tex#L883) | Changing only the bulk charge | [`adjusted_fixed`](../DiskDet/SpectralNormalization.lean#L66) |
| [Proposition 4.3](../source/main.tex#L914) | Dimension and singularity of length laws | [`geometry`](../DiskDet/PaperGeometry.lean#L30)<br>[`dimension`](../DiskDet/PaperGeometry.lean#L47)<br>[`separation`](../DiskDet/PaperGeometry.lean#L52)<br>[`measurable_fullMassDimension`](../DiskDet/CarrierMeasurability.lean#L142)<br>[`automorphism_dimension`](../DiskDet/AutomorphismDimension.lean#L68) |
| [Corollary 4.4](../source/main.tex#L926) | When the limit is a standard disk | [`standard_limit`](../DiskDet/PaperGeometry.lean#L91)<br>[`normalized_boundary`](../DiskDet/PaperGeometry.lean#L61)<br>[`adjusted_fixed`](../DiskDet/SpectralNormalization.lean#L66) |
| [Lemma 4.5](../source/main.tex#L958) | Three marked insertions | [`field_marked_projections`](../DiskDet/DiskInsertionField.lean#L174) |
| [Lemma 4.9](../source/main.tex#L1054) | Harmonic tail after conditioning | [`tail_bound`](../DiskDet/PaperModes.lean#L59) |
| [Proposition 4.10](../source/main.tex#L1073) | Correction for a new boundary charge | [`adjusted_change`](../DiskDet/SpectralNormalization.lean#L94)<br>[`adjusted_normalization`](../DiskDet/PaperNormalization.lean#L20) |
| [Proposition 4.11](../source/main.tex#L1117) | Length and constant from the harmonic field | [`harmonic_readout`](../DiskDet/PaperReadout.lean#L25)<br>[`family_mode_readout`](../DiskDet/FamilyModeReadout.lean#L80) |
| [Corollary 4.12](../source/main.tex#L1155) | Joint recovery from low modes | [`joint_recovery`](../DiskDet/EndpointLimits.lean#L27) |
| [Proposition 4.13](../source/main.tex#L1173) | Keeping the original length record | [`original_length_limits`](../DiskDet/EndpointLimits.lean#L48) |
| [Lemma A.1](../source/main.tex#L1307) | Critical boundary length | [`critical_passage`](../DiskDet/CriticalSemicircle.lean#L28)<br>[`critical_geometry`](../DiskDet/CriticalSemicircle.lean#L37) |
| [Lemma A.2](../source/main.tex#L1327) | Circle chaos and boundary length | [`subcritical_boundary_chaos`](../DiskDet/SemicircleSubcriticalIdentity.lean#L99)<br>[`critical_geometry`](../DiskDet/CriticalSemicircle.lean#L37) |
| [Lemma A.3](../source/main.tex#L1348) | Length depends on harmonic data | [`length_from_harmonic`](../DiskDet/SemicircleBoundary.lean#L37)<br>[`critical_harmonic`](../DiskDet/CriticalSemicircle.lean#L63) |
| [Input B](../source/main.tex#L1385) | Subcritical disk law | [`input_B`](../DiskDet/StripInputB.lean#L89)<br>[`exists_unique_subcritical`](../DiskDet/StripMovingExistence.lean#L75)<br>[`ordinary_chart`](../DiskDet/StripMovingOrdinary.lean#L68) |
| [Input C](../source/main.tex#L1402) | Near-critical disk convergence | [`input_C`](../DiskDet/StripInputC.lean#L62)<br>[`convergence`](../DiskDet/StripInputC.lean#L75)<br>[`exists_unique_high`](../DiskDet/StripInputC.lean#L37)<br>[`tendsto_iff`](../DiskDet/LocalCutoffTopology.lean#L52) |
| [Lemma B.1](../source/main.tex#L1485) | Half-plane normalization | [`half_plane_normalization`](../DiskDet/UpperSeries.lean#L76) |
| [Lemma B.2](../source/main.tex#L1517) | Marked embedding formula | [`marked_embedding`](../DiskDet/StripMovingMarkedEmbedding.lean#L71)<br>[`integral_haar`](../DiskDet/PaperHaar.lean#L26) |
| [Lemma C.1](../source/main.tex#L1593) | Translation of the harmonic part | [`translation`](../DiskDet/PaperModes.lean#L28)<br>[`paperModes_eq`](../DiskDet/PaperModes.lean#L24) |
| [Lemma C.2](../source/main.tex#L1619) | Density of the harmonic projection | [`projected_density`](../DiskDet/PaperModes.lean#L35)<br>[`density_limit`](../DiskDet/PaperModes.lean#L75) |
| [Lemma C.3](../source/main.tex#L1654) | Conditional moment of a high mode | [`high_mode`](../DiskDet/PaperModes.lean#L49) |

## Proof routes

The [machine-readable inventory](coverage.json) uses the manuscript's LaTeX labels as stable identifiers. Each entry includes the exact statement, its digest, the corresponding declarations and a short account of the proof. See also the [formal inputs](CITED_INPUTS.md) and [audit report](../release/verification.json).

**Theorem 1.4.** At a finite cutoff, separate the determinant into the bulk energy, the harmonic energy and the constant term. Changing the Gaussian variances gives the exact projected law. The two tails tend to zero independently of the relative cutoff rates.

**Theorem 1.7.** The invariant mark gives the obstruction below the boundary threshold. Above it and at equality, the marked integral produces the perimeter mixture. Haar uniqueness fixes the remaining multiplicative constant.

**Theorem 1.8.** For fixed boundary charge, changing the independent Gaussian bulk preserves the length record. When the boundary charge changes, the marked density and the perimeter correction match the retained coordinates. Tail estimates yield convergence of the centered field.

**Proposition 2.2.** Split the weak Dirichlet space into the zero-boundary part and its harmonic complement. The harmonic series vanishes at the origin and gives the logarithmic covariance. The law is independent of the weak basis.

**Proposition 2.3.** Pull back the zero-boundary Gaussian by the disk automorphism. Recenter the harmonic field at the image of zero and track the density of the additive constant under that change of chart.

**Lemma 2.5.** Bulk projections converge almost surely and in mean square. Subtracting the bulk recovers the harmonic part. Bounding its value at the origin gives a countable cover of finite measure for every positive boundary charge.

**Input A.** The manuscript cites the conformal anomaly formula. The formalization constructs the relative determinant from the Dirichlet spectra and proves the heat expansion. Zero total flux removes the normal-derivative term.

**Proposition 3.2.** The three-point law splits as a product of a Gaussian bulk and a harmonic field paired with its boundary length. The projected bulk converges almost surely. Shifting only the harmonic coordinate gives the joint critical limit.

**Proposition 3.5.** Rotate the critical Gaussian bulk and an independent Dirichlet field. Conformal invariance allows the independent field to be sampled before choosing the new chart. An explicit construction realizes the required two-mark marginal.

**Proposition 3.6.** Disintegrate the marked law over perimeter and the embedding. Integrating out the marks gives the joint formula for field and length. Both formulas have the same positive constant for a fixed Haar measure, independently of the bulk charge.

**Proposition 4.1.** The tilt changes only the retained Gaussian variances. Each cutoff preserves the boundary law, and the omitted bulk tail tends to zero in the field norm.

**Proposition 4.3.** Transport full support and dimension to the three-point chart. The dimension is Borel and invariant under disk automorphisms. Different exponents give mutually singular length laws.

**Corollary 4.4.** Divide the boundary measure by the perimeter. Its dimension determines the retained exponent. The limit is standard exactly when the retained boundary charge equals the maximum of 2 and the new bulk charge.

**Lemma 4.5.** The three insertions translate the retained harmonic vector. Its Gaussian density gives the three evaluations of the harmonic projection, and the additive coordinate accounts for the constant in the exponent.

**Lemma 4.9.** Condition on the retained modes. A uniform estimate for the exponential moment of each higher mode bounds its second moment. Orthogonality then reduces the tail estimate to a summable scalar series.

**Proposition 4.10.** Multiply the determinant ratios by the mark and perimeter factors. The normalizing mass is computed explicitly. After normalization the retained coordinates have their target law, and the two tails vanish at arbitrary relative rates.

**Proposition 4.11.** The harmonic field determines the length measure up to a scalar. At fixed perimeter, its total mass recovers the additive constant. Normalizing and multiplying by the perimeter gives the length measure.

**Corollary 4.12.** Recover the target length and constant from the harmonic coefficients. Forecast the scalar after the deterministic shift and the bounded transform. Finite-coordinate matching transfers these approximations to the tilted source.

**Proposition 4.13.** Compactness of probability measures on the boundary gives tightness together with the field limit. Comparing the original length record with the recovered target length proves singularity for every subsequential limit.

**Lemma A.1.** Use the same Gaussian sample at successive boundary exponents. Multiplying the subcritical length by the specified inverse distance to criticality gives convergence in probability to the critical boundary measure.

**Lemma A.2.** Compare the semicircle and circle constructions on the same sample. Normalization cancels the deterministic conversion factor. Both the subcritical and critical arguments retain full support and exclude atoms.

**Lemma A.3.** Read the Gaussian harmonic coefficients from the distribution. The subcritical length and the critical rescaled limit can each be reconstructed measurably from these coefficients.

**Input B.** The formal proof starts with the two-pole strip law, samples an extra point from length and compares invariant tests. Restoring the independent bulk gives the normalized insertion formula jointly for the field and the whole boundary measure.

**Input C.** In the original chart, the two conditioned Brownian halves and the lateral boundary measures give a joint limit after rescaling. Integrability permits the perimeter bias and logarithmic normalization. Three fresh marks are sampled only afterward.

**Lemma B.1.** Compare the pulled-back half-plane field with the pinned disk field on compactly supported smooth test densities. The change of variable in the additive coordinate supplies the factor of the background charge.

**Lemma B.2.** Retain all three ordered marks in the embedding integral. Tracking the deterministic conversion of length units gives the marked law in the semicircle convention. The unmarked formula follows by forgetting the marks.

**Lemma C.1.** Translate the retained harmonic vector and reweight its boundary measure. The Gaussian change of density, the insertion term and the changed total length combine into the joint translation formula.

**Lemma C.2.** Integrating the translation identity gives the projected density. The logarithmic bound controls its variation on compact sets and yields locally uniform convergence as the boundary exponent approaches two.

**Lemma C.3.** Translate one higher mode in both directions while keeping the lower projection fixed. Averaging the two exponential inequalities gives the conditional hyperbolic cosine bound for either real mode.
