# The manuscript statements in Lean

Lean printed 62 distinct signatures for the 29 rows of the [coverage table](PAPER_COVERAGE.md). Each heading links to the corresponding statement in the accompanying paper. Several results use more than one theorem or a named predicate. The linked source files in the table give the definitions.

Project source digest `b6e7c39a88b6ad7d1e7503c1caafd0bd56e904417f6935e483aeecae86a2026b`. Generated with [paper_statements.py](../scripts/paper_statements.py).

## [Theorem 1.4](../source/main.tex#L300) · Two charges and the full field

```lean
DiskDet.Sobolev.DirichletHeat.spectral_disk_weighting (B : DiskDet.Sobolev.SmoothBasis) {p q b d : ℝ} (hp : 0 < p)
  (hq : 0 < q) (hb : 0 < b) (hd : 0 < d) :
  DiskDet.Sobolev.Conclusions B q d
    (fun n m =>
      (DiskDet.Sobolev.diskLaw B p b).withDensity
        (DiskDet.Sobolev.diskWeight B DiskDet.Sobolev.DirichletHeat.spectralRatio p q b d n m))
    fun n m => DiskDet.Sobolev.cutoffCentered B n m p q b d
```

```lean
DiskDet.Sobolev.has_smooth_basis : Nonempty DiskDet.Sobolev.SmoothBasis
```

```lean
DiskDet.Sobolev.DirichletHeat.spectral_cutoff_log (B : DiskDet.Sobolev.SmoothBasis) (n k : ℕ) (x y : ℕ → ℝ) (u : ℝ) :
  Real.log
      (DiskDet.Sobolev.DirichletHeat.spectralRatio
        (↑(DiskDet.Sobolev.interiorCut B n x) + DiskDet.Sobolev.boundaryCut k y u)) =
    -DiskDet.Gaussian.energy (DiskDet.SequenceLaw.firstModes n x) / 6 -
        DiskDet.Gaussian.energy (DiskDet.SequenceLaw.firstModes k y) / 6 -
      u / 3
```

## [Theorem 1.7](../source/main.tex#L378) · When a uniform embedding exists

```lean
DiskDet.TripleAction.Paper.criterion (A : DiskDet.Sobolev.SmoothBasis)
  {M : MeasureTheory.Measure DiskDet.MobiusChart.Triple}
  (hm : DiskDet.TripleAction.DiskHaar DiskDet.TripleAction.target M) (B₀ D : DiskDet.Sobolev.SmoothBasis) {p b : ℝ}
  (hp : 0 < p) (hb : 0 < b) :
  have L := DiskDet.TripleAction.localLaw B₀ p b;
  (2 ≤ b ↔
      DiskDet.UniformEmbedding.Embedded L M (DiskDet.TripleAction.change DiskDet.TripleAction.target)
        (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target)) ∧
    (DiskDet.UniformEmbedding.Embedded L M (DiskDet.TripleAction.change DiskDet.TripleAction.target)
          (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target) ↔
        DiskDet.UniformEmbedding.Marked L (DiskDet.TripleAction.change DiskDet.TripleAction.target)
          (DiskDet.TripleAction.inverseEdge DiskDet.TripleAction.target)) ∧
      (2 ≤ b →
        ∃ a,
          ∃ (ha : a ∈ Set.Ioc 0 2),
            DiskDet.ModeChange.boundaryCharge a = b ∧
              0 < DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperConstant A ha ∧
                ∃ c,
                  c ≠ 0 ∧
                    c ≠ ⊤ ∧
                      M = c • DiskDet.TripleAction.imageHaar DiskDet.TripleAction.target ∧
                        MeasureTheory.SigmaFinite (c⁻¹ • DiskDet.TripleAction.Paper.quotient A ha D p) ∧
                          DiskDet.UniformEmbedding.Uniform L M (DiskDet.TripleAction.change DiskDet.TripleAction.target)
                              (c⁻¹ • DiskDet.TripleAction.Paper.quotient A ha D p)
                              (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target) ∧
                            ∀ (δ : MeasureTheory.Measure (DiskDet.TripleAction.Surface DiskDet.TripleAction.target)),
                              DiskDet.UniformEmbedding.Uniform L M
                                  (DiskDet.TripleAction.change DiskDet.TripleAction.target) δ
                                  (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target) →
                                δ = c⁻¹ • DiskDet.TripleAction.Paper.quotient A ha D p)
```

```lean
DiskDet.TripleAction.Paper.haar (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2)
  {M : MeasureTheory.Measure DiskDet.MobiusChart.Triple}
  (hm : DiskDet.TripleAction.DiskHaar DiskDet.TripleAction.target M) (B₀ D : DiskDet.Sobolev.SmoothBasis) {p : ℝ}
  (hp : 0 < p) :
  have L := DiskDet.TripleAction.localLaw B₀ p (DiskDet.ModeChange.boundaryCharge a);
  have μ := DiskDet.TripleAction.Paper.quotient A ha D p;
  ∃ c,
    c ≠ 0 ∧
      c ≠ ⊤ ∧
        M = c • DiskDet.TripleAction.imageHaar DiskDet.TripleAction.target ∧
          MeasureTheory.SigmaFinite (c⁻¹ • μ) ∧
            DiskDet.UniformEmbedding.Uniform L M (DiskDet.TripleAction.change DiskDet.TripleAction.target) (c⁻¹ • μ)
                (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target) ∧
              ∀ (δ : MeasureTheory.Measure (DiskDet.TripleAction.Surface DiskDet.TripleAction.target)),
                DiskDet.UniformEmbedding.Uniform L M (DiskDet.TripleAction.change DiskDet.TripleAction.target) δ
                    (DiskDet.TripleAction.chartOf DiskDet.TripleAction.target) →
                  δ = c⁻¹ • μ
```

```lean
DiskDet.TripleAction.Paper.integral_haar (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2)
  {M : MeasureTheory.Measure DiskDet.MobiusChart.Triple}
  (hm : DiskDet.TripleAction.DiskHaar DiskDet.TripleAction.target M) :
  ∃ k,
    0 < k ∧
      k < ⊤ ∧
        ∀ (B₀ D : DiskDet.Sobolev.SmoothBasis) (p : ℝ),
          0 < p →
            (∀ (F : DiskDet.CriticalLocalization.State → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      DiskDet.TripleAction.markTest DiskDet.TripleAction.target F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.reembed DiskDet.TripleAction.target g
                                x) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)) ∧
              ∀ (F : DiskDet.CriticalLocalization.Pair → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.weyl DiskDet.TripleAction.target (x.1, g),
                                DiskDet.TripleAction.push g DiskDet.TripleAction.target
                                  x.2) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.adjusted_local (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) (p : ℝ) {L : ℝ} (hl : 0 < L) :
  MeasureTheory.Measure.map DiskDet.TripleAction.Palm.localPair
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A h) p a L.toNNReal) =
    DiskDet.TripleAction.fullAt A p a L (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A h)
```

## [Theorem 1.8](../source/main.tex#L414) · Weighting a disk of fixed perimeter

```lean
DiskDet.Semicircle.adjusted_fixed (A : DiskDet.Sobolev.SmoothBasis) {a p q : ℝ} (ha : a ∈ Set.Ioc 0 2) (L : NNReal)
  (hp : 0 < p) (hq : 0 < q) :
  have P := fun n =>
    DiskDet.Sobolev.pairLaw A (DiskDet.Sobolev.scaled (DiskDet.Semicircle.adjustedFamily A ha) a L) n p q;
  (∀ (n : ℕ),
      ↑(P n) =
        (↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) p a L)).withDensity
          (DiskDet.Sobolev.perimeterWeight A DiskDet.Sobolev.DirichletHeat.spectralRatio n p q)) ∧
    (∀ (n : ℕ),
        MeasureTheory.Measure.map Prod.snd ↑(P n) =
          MeasureTheory.Measure.map (DiskDet.Sobolev.dilate L ∘ Prod.snd) ↑(DiskDet.Semicircle.adjustedFamily A ha)) ∧
      Filter.Tendsto P Filter.atTop (nhds (DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) q a L))
```

```lean
DiskDet.Semicircle.adjusted_change (A : DiskDet.Sobolev.SmoothBasis) {a b p q : ℝ} (ha : a ∈ Set.Ioc 0 2)
  (hb : b ∈ Set.Ioc 0 2) (hp : 0 < p) (hq : 0 < q) (L K : NNReal) :
  have Q := DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A hb) q b K;
  (∀ (i : ℕ × ℕ),
      MeasureTheory.IsProbabilityMeasure (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i) ∧
        MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskHeads A i)
            (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i) =
          MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskHeads A i) ↑Q) ∧
    ∃ laws,
      (∀ (i : ℕ × ℕ),
          ↑(laws i) =
            MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskRead A)
              (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i)) ∧
        Filter.Tendsto laws Filter.atTop (nhds (MeasureTheory.ProbabilityMeasure.map Q ⋯))
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.ordinary_at_length (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) {L : ℝ} (hl : 0 < L) :
  ↑(DiskDet.TripleAction.atLength a L (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.threePoint A h)) =
    MeasureTheory.Measure.map DiskDet.TripleAction.Palm.localPair
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A h) (DiskDet.ModeChange.boundaryCharge a) a
          L.toNNReal)
```

## [Proposition 2.2](../source/main.tex#L456) · Splitting the free-boundary field

```lean
DiskDet.Sobolev.Neumann.weak_boundary_split (B : DiskDet.Sobolev.SmoothBasis) (b : DiskDet.Sobolev.Neumann.WeakBasis) :
  MeasureTheory.MeasurePreserving (DiskDet.Sobolev.freeBulk B) DiskDet.Sobolev.freeSource
      ↑(DiskDet.Sobolev.gaussianLaw B.e) ∧
    MeasureTheory.MeasurePreserving (fun s => DiskDet.Sobolev.freeBulk B s + DiskDet.Sobolev.freeHarmonic s)
        DiskDet.Sobolev.freeSource (DiskDet.Sobolev.Neumann.weakLaw b) ∧
      ProbabilityTheory.IndepFun (DiskDet.Sobolev.freeBulk B) DiskDet.Sobolev.freeHarmonic DiskDet.Sobolev.freeSource ∧
        ProbabilityTheory.IndepFun (DiskDet.Sobolev.freeBulk B) DiskDet.Sobolev.freeValues DiskDet.Sobolev.freeSource ∧
          (∀ᵐ (s : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
              DiskDet.Sobolev.Represents (DiskDet.Sobolev.freeHarmonic s) (DiskDet.HarmonicMass.field s.2) ∧
                InnerProductSpace.HarmonicOnNhd (DiskDet.HarmonicMass.field s.2) DiskDet.Sobolev.D ∧
                  DiskDet.HarmonicMass.field s.2 0 = 0) ∧
            (∀ (z w : ↑DiskDet.Sobolev.D),
                ProbabilityTheory.covariance (fun s => DiskDet.Sobolev.freeValues s z)
                    (fun s => DiskDet.Sobolev.freeValues s w) DiskDet.Sobolev.freeSource =
                  DiskDet.HarmonicKernel.K ↑z ↑w) ∧
              ∀ (n : ℕ) (c : Fin n → ℝ) (z : Fin n → ↑DiskDet.Sobolev.D),
                MeasureTheory.Measure.map (fun s => ∑ i, c i * DiskDet.Sobolev.freeValues s (z i))
                    DiskDet.Sobolev.freeSource =
                  ProbabilityTheory.gaussianReal 0
                    (∑ i, ∑ k, c i * c k * DiskDet.HarmonicKernel.K ↑(z i) ↑(z k)).toNNReal
```

```lean
DiskDet.Sobolev.Neumann.weakLaw_independent (b c : DiskDet.Sobolev.Neumann.WeakBasis) :
  DiskDet.Sobolev.Neumann.weakLaw b = DiskDet.Sobolev.Neumann.weakLaw c
```

```lean
DiskDet.Sobolev.Neumann.weakBasis_nonempty : Nonempty DiskDet.Sobolev.Neumann.WeakBasis
```

## [Proposition 2.3](../source/main.tex#L479) · Conformal invariance

```lean
DiskDet.Sobolev.conformal_invariance {ψ χ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ DiskDet.Sobolev.D)
  (hχ : DifferentiableOn ℂ χ DiskDet.Sobolev.D) (mψ : Set.MapsTo ψ DiskDet.Sobolev.D DiskDet.Sobolev.D)
  (mχ : Set.MapsTo χ DiskDet.Sobolev.D DiskDet.Sobolev.D) (hl : Set.LeftInvOn χ ψ DiskDet.Sobolev.D)
  (hr : Set.LeftInvOn ψ χ DiskDet.Sobolev.D) :
  ∃ T,
    DiskDet.Sobolev.IsWeyl ψ χ T ∧
      ∀ (B : DiskDet.Sobolev.SmoothBasis) (p q : ℝ),
        0 < p →
          0 < q → MeasureTheory.MeasurePreserving T (DiskDet.Sobolev.diskLaw B p q) (DiskDet.Sobolev.diskLaw B p q)
```

## [Lemma 2.5](../source/main.tex#L532) · Reading the field and proving sigma-finiteness

```lean
DiskDet.Sobolev.projection_recovery.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  (e : ℕ → DiskDet.Sobolev.Test) (he : Orthonormal ℝ (⇑DiskDet.Sobolev.into ∘ e)) (a : ℝ) {G H : Ω → DiskDet.Sobolev.H0}
  (hG : MeasureTheory.MeasurePreserving G μ ↑(DiskDet.Sobolev.gaussianLaw e))
  (hh : ∀ᵐ (z : Ω) ∂μ, DiskDet.Sobolev.WeakHarmonic (H z)) :
  have W := fun z => a • G z + H z;
  (∀ᵐ (z : Ω) ∂μ, Filter.Tendsto (fun n => DiskDet.Sobolev.projection e n (W z)) Filter.atTop (nhds (a • G z))) ∧
    (∀ (n : ℕ),
        MeasureTheory.Integrable (fun z => ‖DiskDet.Sobolev.projection e n (W z) - a • G z‖ ^ 2) μ ∧
          ∫ (z : Ω), ‖DiskDet.Sobolev.projection e n (W z) - a • G z‖ ^ 2 ∂μ =
            a ^ 2 * ∑' (j : ℕ), ‖DiskDet.Sobolev.bulk e (j + n)‖ ^ 2) ∧
      Filter.Tendsto (fun n => ∫ (z : Ω), ‖DiskDet.Sobolev.projection e n (W z) - a • G z‖ ^ 2 ∂μ) Filter.atTop
          (nhds 0) ∧
        Measurable (DiskDet.Sobolev.extractHarmonic e) ∧ ∀ᵐ (z : Ω) ∂μ, DiskDet.Sobolev.extractHarmonic e (W z) = H z
```

```lean
DiskDet.Sobolev.projection_recovery_points.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  (e : ℕ → DiskDet.Sobolev.Test) (he : Orthonormal ℝ (⇑DiskDet.Sobolev.into ∘ e)) (a : ℝ) {G H : Ω → DiskDet.Sobolev.H0}
  (hG : MeasureTheory.MeasurePreserving G μ ↑(DiskDet.Sobolev.gaussianLaw e)) {f : Ω → ℂ → ℝ}
  (hf :
    ∀ᵐ (z : Ω) ∂μ, DiskDet.Sobolev.Represents (H z) (f z) ∧ InnerProductSpace.HarmonicOnNhd (f z) DiskDet.Sobolev.D) :
  Measurable (DiskDet.Sobolev.extractValues e) ∧
    ∀ᵐ (z : Ω) ∂μ, ∀ (x : ↑DiskDet.Sobolev.D), DiskDet.Sobolev.extractValues e (a • G z + H z) x = f z ↑x
```

```lean
DiskDet.Sobolev.Chart.disk_sigma (B : DiskDet.Sobolev.SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
  MeasureTheory.SigmaFinite (DiskDet.Sobolev.diskLaw B p q)
```

## [Input A](../source/main.tex#L575) · Polyakov–Alvarez formula

```lean
DiskDet.Sobolev.DirichletHeat.spectral_anomaly :
  DiskDet.Sobolev.PolyakovAlvarez DiskDet.Sobolev.DirichletHeat.spectralRatio
```

```lean
DiskDet.Sobolev.DirichletHeat.spectral_ratio_spec {q : ℂ → ℝ} (hq : ContDiff ℝ (↑⊤) q) :
  DiskDet.Sobolev.DirichletHeat.IsRelativeDeterminant q (DiskDet.Sobolev.DirichletHeat.spectralRatio q)
```

```lean
DiskDet.Sobolev.DirichletHeat.spectral_ratio_log {q : ℂ → ℝ} (hq : ContDiff ℝ (↑⊤) q) :
  Real.log (DiskDet.Sobolev.DirichletHeat.spectralRatio q) =
    -DiskDet.Sobolev.dirichlet q / 6 - DiskDet.Sobolev.boundaryMean q / 3 - DiskDet.Sobolev.fluxMean q / 2
```

## [Proposition 3.2](../source/main.tex#L690) · Independence in the three-point chart

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.disk_split (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) :
  DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.threePoint A h =
    DiskDet.Sobolev.NearCritical.combined A DiskDet.Sobolev.localCode
      (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A h)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.recover_parts (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) :
  MeasureTheory.Measure.map (DiskDet.Sobolev.NearCritical.code A DiskDet.Sobolev.localCoefficient)
        ↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.threePoint A h) =
      DiskDet.SequenceLaw.source 1 ∧
    MeasureTheory.Measure.map
        (DiskDet.Sobolev.NearCritical.split A DiskDet.Sobolev.localCode DiskDet.Sobolev.localCoefficient)
        ↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.threePoint A h) =
      (↑(DiskDet.Sobolev.gaussianLaw A.e)).prod
        ↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A h)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.projections_ae (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) :
  ∀ᵐ (z :
    DiskDet.Sobolev.LocalDual ×
      MeasureTheory.ProbabilityMeasure
        DiskDet.ModeChange.TranslationTail.Boundary) ∂↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.threePoint
        A h),
    Filter.Tendsto
      (fun n =>
        DiskDet.Readout.partialSum (DiskDet.Sobolev.bulk A.e) n
          (DiskDet.Sobolev.NearCritical.code A DiskDet.Sobolev.localCoefficient z))
      Filter.atTop
      (nhds (DiskDet.Sobolev.NearCritical.split A DiskDet.Sobolev.localCode DiskDet.Sobolev.localCoefficient z).1)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonic_part (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) :
  ∀ᵐ (z :
    DiskDet.Sobolev.NearCritical.Chart) ∂↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
        h),
    DiskDet.Sobolev.LocalHarmonic z.1
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.joint_limit (A : DiskDet.Sobolev.SmoothBasis) {c : ℕ → ℝ}
  (hc : ∀ (n : ℕ), c n ∈ Set.Ioo 0 2) (ht : Filter.Tendsto c Filter.atTop (nhds 2)) :
  Filter.Tendsto
    (fun n =>
      (DiskDet.Sobolev.gaussianLaw A.e).prod
        (DiskDet.TripleAction.centered (c n) (DiskDet.TripleAction.criticalScale (c n))
          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A ⋯)))
    Filter.atTop
    (nhds
      ((DiskDet.Sobolev.gaussianLaw A.e).prod
        (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A ⋯)))
```

## [Proposition 3.5](../source/main.tex#L745) · The standard supercritical family

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.supercritical_rotation (A : DiskDet.Sobolev.SmoothBasis)
  {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) (L : NNReal) :
  have h₂ := ⋯;
  have μ := ↑(DiskDet.Sobolev.gaussianLaw A.e);
  MeasureTheory.Measure.map (DiskDet.Sobolev.liouvillePair q)
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A h₂) q 2 L) =
    MeasureTheory.Measure.map (DiskDet.Sobolev.supercritical q L)
      ((↑(DiskDet.Semicircle.adjustedFamily A h₂)).prod (μ.prod μ))
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.supercritical_law (A : DiskDet.Sobolev.SmoothBasis)
  (σ : MeasureTheory.ProbabilityMeasure DiskDet.TripleAction.ExtraField.TwoMarked)
  (hσ : DiskDet.TripleAction.ExtraField.forgetTwo σ = DiskDet.TripleAction.Strip.Radius.Fixed.projectedCritical A)
  {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
  have h₂ := ⋯;
  ↑(DiskDet.TripleAction.selected DiskDet.TripleAction.target ⋯
        (DiskDet.TripleAction.disksAt 2
          (DiskDet.TripleAction.ExtraField.forgetTwo (DiskDet.TripleAction.ExtraField.withExtraField A q σ)))
        L) =
    MeasureTheory.Measure.map DiskDet.TripleAction.Palm.localPair
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A h₂) q 2 L.toNNReal)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.supercritical_two_marks (A : DiskDet.Sobolev.SmoothBasis)
  {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
  have h₂ := ⋯;
  have σ := DiskDet.TripleAction.ExtraField.attachTwo (DiskDet.TripleAction.Strip.Radius.Fixed.projectedCritical A);
  ↑(DiskDet.TripleAction.selected DiskDet.TripleAction.target ⋯
        (DiskDet.TripleAction.disksAt 2
          (DiskDet.TripleAction.ExtraField.forgetTwo (DiskDet.TripleAction.ExtraField.withExtraField A q σ)))
        L) =
    MeasureTheory.Measure.map DiskDet.TripleAction.Palm.localPair
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A h₂) q 2 L.toNNReal)
```

## [Proposition 3.6](../source/main.tex#L777) · The uniform perimeter formula

```lean
DiskDet.TripleAction.Paper.integral_haar (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2)
  {M : MeasureTheory.Measure DiskDet.MobiusChart.Triple}
  (hm : DiskDet.TripleAction.DiskHaar DiskDet.TripleAction.target M) :
  ∃ k,
    0 < k ∧
      k < ⊤ ∧
        ∀ (B₀ D : DiskDet.Sobolev.SmoothBasis) (p : ℝ),
          0 < p →
            (∀ (F : DiskDet.CriticalLocalization.State → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      DiskDet.TripleAction.markTest DiskDet.TripleAction.target F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.reembed DiskDet.TripleAction.target g
                                x) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)) ∧
              ∀ (F : DiskDet.CriticalLocalization.Pair → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.weyl DiskDet.TripleAction.target (x.1, g),
                                DiskDet.TripleAction.push g DiskDet.TripleAction.target
                                  x.2) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)
```

```lean
DiskDet.TripleAction.Paper.perimeter_common (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
    ∀ (c : ℝ),
      DiskDet.PerimeterDraw.length
          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha
            (DiskDet.CriticalLocalization.common (DiskDet.ModeChange.boundaryCharge a) c ω.2)) =
        DiskDet.TripleAction.Palm.stretch a (DiskDet.ModeChange.boundaryCharge a * c) •
          ↑(DiskDet.TripleAction.Paper.freeLength ha ω)
```

## [Proposition 4.1](../source/main.tex#L883) · Changing only the bulk charge

```lean
DiskDet.Semicircle.adjusted_fixed (A : DiskDet.Sobolev.SmoothBasis) {a p q : ℝ} (ha : a ∈ Set.Ioc 0 2) (L : NNReal)
  (hp : 0 < p) (hq : 0 < q) :
  have P := fun n =>
    DiskDet.Sobolev.pairLaw A (DiskDet.Sobolev.scaled (DiskDet.Semicircle.adjustedFamily A ha) a L) n p q;
  (∀ (n : ℕ),
      ↑(P n) =
        (↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) p a L)).withDensity
          (DiskDet.Sobolev.perimeterWeight A DiskDet.Sobolev.DirichletHeat.spectralRatio n p q)) ∧
    (∀ (n : ℕ),
        MeasureTheory.Measure.map Prod.snd ↑(P n) =
          MeasureTheory.Measure.map (DiskDet.Sobolev.dilate L ∘ Prod.snd) ↑(DiskDet.Semicircle.adjustedFamily A ha)) ∧
      Filter.Tendsto P Filter.atTop (nhds (DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) q a L))
```

## [Proposition 4.3](../source/main.tex#L914) · Dimension and singularity of length laws

```lean
DiskDet.TripleAction.Paper.geometry (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  ∀ᵐ (z :
    DiskDet.Sobolev.NearCritical.Chart) ∂↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
        ha),
    (↑(DiskDet.TripleAction.Palm.MarkLimit.Block.chartCircle z)).IsOpenPosMeasure ∧
      DiskDet.PerimeterDimension.fullMassDimension ↑(DiskDet.TripleAction.Palm.MarkLimit.Block.chartCircle z) =
          ENNReal.ofReal (1 - a ^ 2 / 4) ∧
        MeasureTheory.NoAtoms ↑z.2
```

```lean
DiskDet.TripleAction.Paper.dimension (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  ∀ᵐ (μ :
    MeasureTheory.ProbabilityMeasure DiskDet.UniformEmbedding.Boundary) ∂↑(DiskDet.TripleAction.Paper.boundary A ha),
    DiskDet.PerimeterDimension.fullMassDimension ↑μ = ENNReal.ofReal (1 - a ^ 2 / 4)
```

```lean
DiskDet.TripleAction.Paper.separation (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) {b : ℝ}
  (hb : b ∈ Set.Ioc 0 2) (hne : a ≠ b) :
  (↑(DiskDet.TripleAction.Paper.boundary A ha)).MutuallySingular ↑(DiskDet.TripleAction.Paper.boundary A hb)
```

```lean
DiskDet.PerimeterDimension.measurable_fullMassDimension.{u_1} {X : Type u_1} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] : Measurable fun μ => DiskDet.PerimeterDimension.fullMassDimension ↑μ
```

```lean
DiskDet.Sobolev.Change.RadialDimension.automorphism_dimension {ψ χ : ℂ → ℂ}
  (hψ : DifferentiableOn ℂ ψ DiskDet.Sobolev.D) (hχ : DifferentiableOn ℂ χ DiskDet.Sobolev.D)
  (mψ : Set.MapsTo ψ DiskDet.Sobolev.D DiskDet.Sobolev.D) (mχ : Set.MapsTo χ DiskDet.Sobolev.D DiskDet.Sobolev.D)
  (hl : Set.LeftInvOn χ ψ DiskDet.Sobolev.D) (hr : Set.LeftInvOn ψ χ DiskDet.Sobolev.D) :
  ∃ c,
    Set.EqOn ψ c.act DiskDet.Sobolev.D ∧
      Set.EqOn χ c.inv.act DiskDet.Sobolev.D ∧
        ∀ (μ : MeasureTheory.Measure DiskDet.UniformEmbedding.Boundary),
          DiskDet.PerimeterDimension.fullMassDimension (MeasureTheory.Measure.map c.move μ) =
            DiskDet.PerimeterDimension.fullMassDimension μ
```

## [Corollary 4.4](../source/main.tex#L926) · When the limit is a standard disk

```lean
DiskDet.TripleAction.Paper.standard_limit (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) {L : NNReal}
  (hl : 0 < L) (q : ℝ) :
  (∃ b,
      ∃ (hb : b ∈ Set.Ioc 0 2),
        DiskDet.ModeChange.boundaryCharge b = max q 2 ∧
          DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) q a L =
            DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A hb) q b L) ↔
    max q 2 = DiskDet.ModeChange.boundaryCharge a
```

```lean
DiskDet.TripleAction.Paper.normalized_boundary (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2)
  {L : NNReal} (hl : 0 < L) (q : ℝ) :
  MeasureTheory.Measure.map
      (DiskDet.TripleAction.Palm.MarkLimit.Block.boundaryRecord ∘ DiskDet.Sobolev.background 2 L⁻¹)
      ↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) q a L) =
    ↑(DiskDet.TripleAction.Paper.boundary A ha)
```

```lean
DiskDet.Semicircle.adjusted_fixed (A : DiskDet.Sobolev.SmoothBasis) {a p q : ℝ} (ha : a ∈ Set.Ioc 0 2) (L : NNReal)
  (hp : 0 < p) (hq : 0 < q) :
  have P := fun n =>
    DiskDet.Sobolev.pairLaw A (DiskDet.Sobolev.scaled (DiskDet.Semicircle.adjustedFamily A ha) a L) n p q;
  (∀ (n : ℕ),
      ↑(P n) =
        (↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) p a L)).withDensity
          (DiskDet.Sobolev.perimeterWeight A DiskDet.Sobolev.DirichletHeat.spectralRatio n p q)) ∧
    (∀ (n : ℕ),
        MeasureTheory.Measure.map Prod.snd ↑(P n) =
          MeasureTheory.Measure.map (DiskDet.Sobolev.dilate L ∘ Prod.snd) ↑(DiskDet.Semicircle.adjustedFamily A ha)) ∧
      Filter.Tendsto P Filter.atTop (nhds (DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) q a L))
```

## [Lemma 4.5](../source/main.tex#L958) · Three marked insertions

```lean
DiskDet.DiskInsertions.field_marked_projections (B : DiskDet.Sobolev.SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q) (β : ℝ)
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
  MeasureTheory.Measure.map (DiskDet.Sobolev.projections B N M)
      ((DiskDet.Sobolev.diskLaw B q q).withDensity
        (DiskDet.DiskInsertions.density B ζ q β ∘ DiskDet.TwoCharge.retained N M ∘ DiskDet.Sobolev.coordinates B)) =
    MeasureTheory.Measure.map (DiskDet.Sobolev.projections B N M) (DiskDet.DiskInsertions.insertedField B q β)
```

## [Lemma 4.9](../source/main.tex#L1054) · Harmonic tail after conditioning

```lean
DiskDet.TripleAction.Paper.tail_bound (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) (M : ℕ) :
  have q := DiskDet.ModeChange.boundaryCharge a;
  have μ := ↑(DiskDet.TripleAction.Paper.paperModes A ha);
  have H := fun w => ∑' (j : ℕ), DiskDet.ModeChange.TranslationTail.coeff j w • DiskDet.HarmonicMass.planeMode j;
  (∀ᵐ (w : DiskDet.ModeChange.TranslationTail.State) ∂μ,
      HasSum (fun j => DiskDet.ModeChange.TranslationTail.coeff j w • DiskDet.HarmonicMass.planeMode j) (H w)) ∧
    MeasureTheory.Integrable
        (fun w =>
          ‖H w -
                ∑ j ∈ Finset.range (2 * M),
                  DiskDet.ModeChange.TranslationTail.coeff j w • DiskDet.HarmonicMass.planeMode j‖ ^
            2)
        μ ∧
      ∀ᵐ (w : DiskDet.ModeChange.TranslationTail.State) ∂μ,
        μ[fun v =>
              ‖H v -
                    ∑ j ∈ Finset.range (2 * M),
                      DiskDet.ModeChange.TranslationTail.coeff j v • DiskDet.HarmonicMass.planeMode j‖ ^
                2|MeasurableSpace.comap
                (DiskDet.ModeChange.TranslationTail.projection DiskDet.ModeChange.TranslationTail.coeff M)
                inferInstance]
            w ≤
          4 * Real.pi * Real.exp (DiskDet.ModeChange.momentCost q (DiskDet.ModeChange.speed q a) (4 / a ^ 2 - 2)) /
            (↑M + 1)
```

## [Proposition 4.10](../source/main.tex#L1073) · Correction for a new boundary charge

```lean
DiskDet.Semicircle.adjusted_change (A : DiskDet.Sobolev.SmoothBasis) {a b p q : ℝ} (ha : a ∈ Set.Ioc 0 2)
  (hb : b ∈ Set.Ioc 0 2) (hp : 0 < p) (hq : 0 < q) (L K : NNReal) :
  have Q := DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A hb) q b K;
  (∀ (i : ℕ × ℕ),
      MeasureTheory.IsProbabilityMeasure (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i) ∧
        MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskHeads A i)
            (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i) =
          MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskHeads A i) ↑Q) ∧
    ∃ laws,
      (∀ (i : ℕ × ℕ),
          ↑(laws i) =
            MeasureTheory.Measure.map (DiskDet.TripleAction.Palm.MarkLimit.Block.diskRead A)
              (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i)) ∧
        Filter.Tendsto laws Filter.atTop (nhds (MeasureTheory.ProbabilityMeasure.map Q ⋯))
```

```lean
DiskDet.Semicircle.adjusted_normalization (A : DiskDet.Sobolev.SmoothBasis) {a b p q : ℝ} (ha : a ∈ Set.Ioc 0 2)
  (hb : b ∈ Set.Ioc 0 2) (hp : 0 < p) (hq : 0 < q) (L : NNReal) (i : ℕ × ℕ) :
  ∫⁻ (z : DiskDet.Sobolev.DiskPair),
      DiskDet.TripleAction.Palm.MarkLimit.Block.spectralWeight A ha hb hp hq i
        z ∂↑(DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A ha) p a L) =
    (ENNReal.ofReal
        (DiskDet.ModeChange.factor (DiskDet.TripleAction.Palm.parameters hp ⋯)
          (DiskDet.TripleAction.Palm.parameters hq ⋯) i.1 (2 * i.2)))⁻¹
```

## [Proposition 4.11](../source/main.tex#L1117) · Length and constant from the harmonic field

```lean
DiskDet.TripleAction.Paper.harmonic_readout (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  ∃ R,
    Measurable R ∧
      ∀ᵐ (z :
        DiskDet.Sobolev.NearCritical.Chart) ∂↑(DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily
            A ha),
        ∀ (L : ℝ),
          0 < L →
            have x := DiskDet.TripleAction.putLength L (DiskDet.TripleAction.coefficients a L, z);
            R (DiskDet.TripleAction.Palm.MarkLimit.Block.removeAverage x.1) =
              DiskDet.Sobolev.dilate
                (DiskDet.CriticalLocalization.multiplier
                  (DiskDet.ModeChange.speed (DiskDet.ModeChange.boundaryCharge a) a)
                  (-(DiskDet.Sobolev.localRead DiskDet.Sobolev.average) x.1))
                x.2
```

```lean
DiskDet.TripleAction.Palm.MarkLimit.Block.family_mode_readout (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (ha : a ∈ Set.Ioc 0 2) {L : ℝ} (hl : 0 < L) :
  ∃ C R,
    Measurable C ∧
      Measurable R ∧
        ∀ᵐ (z : DiskDet.Sobolev.NearCritical.Chart) ∂↑(DiskDet.TripleAction.Palm.MarkLimit.Block.unitFamily A ha),
          R (DiskDet.TripleAction.Palm.MarkLimit.Block.recordAt a z).1 =
              (DiskDet.TripleAction.Palm.MarkLimit.Block.recordAt a z).2 ∧
            C (DiskDet.TripleAction.Palm.MarkLimit.Block.recordAt a z).1 =
              (DiskDet.Sobolev.localRead DiskDet.Sobolev.average)
                (DiskDet.TripleAction.putLength L (DiskDet.TripleAction.coefficients a L, z)).1
```

## [Corollary 4.12](../source/main.tex#L1155) · Joint recovery from low modes

```lean
DiskDet.Semicircle.joint_recovery (A : DiskDet.Sobolev.SmoothBasis) {b q : ℝ} (hb : b ∈ Set.Ioc 0 2) (hq : 0 < q)
  (K : NNReal) (hK : 0 < K) :
  ∃ C R,
    ∃ (_ : Measurable C) (hr : Measurable R),
      MeasureTheory.Measure.map (DiskDet.Sobolev.Change.Forecast.giveLength K)
            (MeasureTheory.Measure.map
              (fun z => (DiskDet.Sobolev.Change.centeredSample A z + C z.2.1 • DiskDet.Sobolev.oneImage, R z.2.1))
              (DiskDet.Sobolev.Change.sampleLaw q ↑(DiskDet.TripleAction.Palm.MarkLimit.Block.familyModes A hb))) =
          ↑(DiskDet.TripleAction.Palm.MarkLimit.Block.diskPairLaw A hb q K) ∧
        ∀ {a p : ℝ} (ha : a ∈ Set.Ioc 0 2) (hp : 0 < p) (L : NNReal),
          ∃ laws,
            (∀ (i : ℕ × ℕ),
                ↑(laws i) =
                  MeasureTheory.Measure.map
                    (DiskDet.Sobolev.Change.Forecast.giveLength K ∘
                      DiskDet.Semicircle.familyPredict A hb (DiskDet.Semicircle.shiftScalar b C) hr i ∘
                        DiskDet.TripleAction.Palm.MarkLimit.Block.diskRead A)
                    (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i)) ∧
              Filter.Tendsto laws Filter.atTop
                (nhds (DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A hb) q b K))
```

## [Proposition 4.13](../source/main.tex#L1173) · Keeping the original length record

```lean
DiskDet.Semicircle.original_length_limits (A : DiskDet.Sobolev.SmoothBasis) {a b p q : ℝ} (ha : a ∈ Set.Ioc 0 2)
  (hb : b ∈ Set.Ioc 0 2) (hp : 0 < p) (hq : 0 < q) (L : NNReal) (hL : 0 < L) (hne : a ≠ b) :
  have Q := DiskDet.Sobolev.qDisk A (DiskDet.Semicircle.adjustedFamily A hb) q b L;
  ∃ laws,
    (∀ (i : ℕ × ℕ),
        ↑(laws i) =
          MeasureTheory.Measure.map (DiskDet.Sobolev.Change.Retained.observePair A)
            (DiskDet.Semicircle.adjustedTilt A ha hb hp hq L i)) ∧
      ∀ (i : ℕ → ℕ × ℕ),
        Filter.Tendsto i Filter.atTop Filter.atTop →
          MeasureTheory.IsTightMeasureSet (Set.range fun k => ↑(laws (i k))) ∧
            (∃ μ s, StrictMono s ∧ Filter.Tendsto (fun k => laws (i (s k))) Filter.atTop (nhds μ)) ∧
              ∀ (μ : DiskDet.Sobolev.Ensemble),
                Filter.Tendsto (laws ∘ i) Filter.atTop (nhds μ) →
                  MeasureTheory.Measure.map Prod.fst ↑μ =
                      MeasureTheory.Measure.map (DiskDet.Sobolev.Change.ThreePoint.centerField A) ↑Q ∧
                    (↑μ).MutuallySingular (MeasureTheory.Measure.map (DiskDet.Sobolev.Change.Retained.observePair A) ↑Q)
```

## [Lemma A.1](../source/main.tex#L1307) · Critical boundary length

```lean
DiskDet.Semicircle.critical_passage {β : ℕ → ℝ} (hβ : ∀ (i : ℕ), β i ∈ Set.Ioo 0 2)
  (ht : Filter.Tendsto β Filter.atTop (nhds 2)) :
  DiskDet.CriticalLength.InProbability DiskDet.Sobolev.freeSource
    (fun n ω => (1 / (2 * (2 - β n))).toNNReal • DiskDet.Semicircle.lengthLimit ⋯ ω) DiskDet.Semicircle.criticalLength
```

```lean
DiskDet.Semicircle.critical_geometry :
  ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
    DiskDet.Semicircle.criticalLength ω ≠ 0 ∧
      MeasureTheory.NoAtoms ↑(DiskDet.Semicircle.criticalLength ω) ∧
        (↑(DiskDet.Semicircle.criticalLength ω)).support = Set.univ ∧
          (↑(DiskDet.TripleAction.Palm.MarkLimit.Block.criticalCircle ω.2)).support = Set.univ ∧
            (DiskDet.Semicircle.criticalLength ω).normalize =
                (DiskDet.TripleAction.Palm.MarkLimit.Block.criticalCircle ω.2).normalize ∧
              DiskDet.PerimeterDimension.fullMassDimension ↑(DiskDet.Semicircle.criticalLength ω).normalize = 0
```

## [Lemma A.2](../source/main.tex#L1327) · Circle chaos and boundary length

```lean
DiskDet.Semicircle.subcritical_boundary_chaos (B : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioo 0 2) :
  (∀ (v : ℕ → ℝ),
      (∀ (n : ℕ), 0 < v n) →
        Filter.Tendsto v Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) →
          DiskDet.CriticalLength.InProbability DiskDet.Sobolev.freeSource
            (fun n => DiskDet.Semicircle.arcLength B a (v n)) (DiskDet.Semicircle.lengthLimit ha)) ∧
    ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
      DiskDet.Sobolev.Chart.Barrier.unit ↑(DiskDet.Semicircle.lengthLimit ha ω) =
          DiskDet.Sobolev.Chart.Barrier.unit ↑(DiskDet.Sobolev.Chart.Barrier.Shift.circle ha ω.2) ∧
        DiskDet.PerimeterDimension.fullMassDimension
              (DiskDet.Sobolev.Chart.Barrier.unit ↑(DiskDet.Sobolev.Chart.Barrier.Shift.circle ha ω.2)) =
            ENNReal.ofReal (1 - a ^ 2 / 4) ∧
          (↑(DiskDet.Sobolev.Chart.Barrier.Shift.circle ha ω.2)).support = Set.univ ∧
            MeasureTheory.NoAtoms ↑(DiskDet.Sobolev.Chart.Barrier.Shift.circle ha ω.2)
```

```lean
DiskDet.Semicircle.critical_geometry :
  ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
    DiskDet.Semicircle.criticalLength ω ≠ 0 ∧
      MeasureTheory.NoAtoms ↑(DiskDet.Semicircle.criticalLength ω) ∧
        (↑(DiskDet.Semicircle.criticalLength ω)).support = Set.univ ∧
          (↑(DiskDet.TripleAction.Palm.MarkLimit.Block.criticalCircle ω.2)).support = Set.univ ∧
            (DiskDet.Semicircle.criticalLength ω).normalize =
                (DiskDet.TripleAction.Palm.MarkLimit.Block.criticalCircle ω.2).normalize ∧
              DiskDet.PerimeterDimension.fullMassDimension ↑(DiskDet.Semicircle.criticalLength ω).normalize = 0
```

## [Lemma A.3](../source/main.tex#L1348) · Length depends on harmonic data

```lean
DiskDet.Semicircle.length_from_harmonic (B : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioo 0 2) :
  ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
    DiskDet.Semicircle.lengthLimit ha ω = DiskDet.Semicircle.fromHarmonic B ha (DiskDet.Sobolev.freeHarmonic ω)
```

```lean
DiskDet.Semicircle.critical_harmonic (B : DiskDet.Sobolev.SmoothBasis) :
  ∃ F,
    (Measurable fun h => ↑(F h)) ∧
      ∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
        DiskDet.Semicircle.criticalLength ω = F (DiskDet.Sobolev.freeHarmonic ω)
```

## [Input B](../source/main.tex#L1385) · Subcritical disk law

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.input_B (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (ha : a ∈ Set.Ioo 0 2) :
  (∀ᵐ (ω : DiskDet.Sobolev.FreeSample) ∂DiskDet.Sobolev.freeSource,
      0 < DiskDet.Semicircle.perimeter ha ω ∧ DiskDet.Semicircle.perimeter ha ω < ⊤) ∧
    MeasureTheory.Integrable (DiskDet.Semicircle.powerMass ha) DiskDet.Sobolev.freeSource ∧
      0 < ∫ (ω : DiskDet.Sobolev.FreeSample), DiskDet.Semicircle.powerMass ha ω ∂DiskDet.Sobolev.freeSource ∧
        MeasureTheory.IsProbabilityMeasure (DiskDet.Semicircle.tiltedSource ha) ∧
          MeasureTheory.Measure.map DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.observePair
              ↑(DiskDet.TripleAction.representative DiskDet.TripleAction.target ⋯ a
                  (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.ordinary A ha)) =
            MeasureTheory.Measure.map (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.insertionPair A ha)
              (DiskDet.Semicircle.tiltedSource ha)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.exists_unique_subcritical (A : DiskDet.Sobolev.SmoothBasis)
  {a : ℝ} (ha : a ∈ Set.Ioo 0 2) :
  ∃! ν, DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.SubcriticalDisk A ha ν
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.ordinary_chart (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (ha : a ∈ Set.Ioo 0 2) :
  DiskDet.TripleAction.representative DiskDet.TripleAction.target ⋯ a
      (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.ordinary A ha) =
    DiskDet.Sobolev.NearCritical.combined A DiskDet.Sobolev.localCode
      (DiskDet.TripleAction.centered a (DiskDet.Semicircle.stretch a 0) (DiskDet.TripleAction.Palm.radialChart ⋯ ⋯))
```

## [Input C](../source/main.tex#L1402) · Near-critical disk convergence

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.input_C (A : DiskDet.Sobolev.SmoothBasis)
  {f : ℝ → MeasureTheory.ProbabilityMeasure DiskDet.CriticalLocalization.Pair}
  {ν : MeasureTheory.ProbabilityMeasure DiskDet.CriticalLocalization.Pair}
  (h :
    ∀ (a : ℝ) (ha : a ∈ Set.Ioo 0 2),
      √2 < a → DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.SubcriticalDisk A ha (f a))
  (hν : DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.CriticalDisk A ν) :
  Filter.Tendsto f (nhdsWithin 2 (Set.Iio 2)) (nhds ν)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.convergence (A : DiskDet.Sobolev.SmoothBasis) :
  ∃ f ν,
    (∀ᶠ (a : ℝ) in nhdsWithin 2 (Set.Iio 2),
        ∃ (ha : a ∈ Set.Ioo 0 2),
          DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.SubcriticalDisk A ha (f a)) ∧
      DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.CriticalDisk A ν ∧
        Filter.Tendsto f (nhdsWithin 2 (Set.Iio 2)) (nhds ν)
```

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.exists_unique_high (A : DiskDet.Sobolev.SmoothBasis) :
  ∃! ν, DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Original.CriticalDisk A ν
```

```lean
DiskDet.Sobolev.Cutoff.tendsto_iff.{u_1} {ι : Type u_1} {l : Filter ι} {F : ι → DiskDet.Sobolev.LocalDual}
  {v : DiskDet.Sobolev.LocalDual} :
  Filter.Tendsto F l (nhds v) ↔
    ∀ (χ : DiskDet.Sobolev.Test),
      Filter.Tendsto (fun i => (DiskDet.Sobolev.Cutoff.cut χ) (F i)) l (nhds ((DiskDet.Sobolev.Cutoff.cut χ) v))
```

## [Lemma B.1](../source/main.tex#L1485) · Half-plane normalization

```lean
DiskDet.Upper.half_plane_normalization (B : DiskDet.Sobolev.SmoothBasis) {q : ℝ} (hq : 0 < q) :
  MeasureTheory.Measure.map (DiskDet.Upper.pull q) (DiskDet.Upper.LFH B q) =
    ENNReal.ofReal q • MeasureTheory.Measure.map DiskDet.Upper.diskReads (DiskDet.Sobolev.diskLaw B q q)
```

## [Lemma B.2](../source/main.tex#L1517) · Marked embedding formula

```lean
DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.marked_embedding (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ}
  (h : a ∈ Set.Ioc 0 2) :
  DiskDet.TripleAction.MarkedFormula DiskDet.TripleAction.target a
    (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperConstant A h)
    (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A h)
    (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A h)
```

```lean
DiskDet.TripleAction.Paper.integral_haar (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2)
  {M : MeasureTheory.Measure DiskDet.MobiusChart.Triple}
  (hm : DiskDet.TripleAction.DiskHaar DiskDet.TripleAction.target M) :
  ∃ k,
    0 < k ∧
      k < ⊤ ∧
        ∀ (B₀ D : DiskDet.Sobolev.SmoothBasis) (p : ℝ),
          0 < p →
            (∀ (F : DiskDet.CriticalLocalization.State → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      DiskDet.TripleAction.markTest DiskDet.TripleAction.target F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.reembed DiskDet.TripleAction.target g
                                x) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)) ∧
              ∀ (F : DiskDet.CriticalLocalization.Pair → ENNReal),
                Measurable F →
                  ∫⁻ (w : DiskDet.Sobolev.H0),
                      F
                        (DiskDet.CriticalLocalization.fullPair B₀
                          (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.paperLength A ha)
                          w) ∂DiskDet.Sobolev.diskLaw B₀ p (DiskDet.ModeChange.boundaryCharge a) =
                    k *
                      ∫⁻ (L : ℝ),
                        ∫⁻ (g : DiskDet.MobiusChart.Triple),
                          ∫⁻ (x : DiskDet.CriticalLocalization.Pair),
                            F
                              (DiskDet.TripleAction.weyl DiskDet.TripleAction.target (x.1, g),
                                DiskDet.TripleAction.push g DiskDet.TripleAction.target
                                  x.2) ∂DiskDet.TripleAction.fullAt D p a L
                              (DiskDet.TripleAction.Strip.Radius.Fixed.Reconstruct.Moving.harmonicFamily A
                                ha) ∂M ∂DiskDet.UniformEmbedding.perimeterLaw 1
                          (1 + 2 * DiskDet.ModeChange.boundaryCharge a / a)
```

## [Lemma C.1](../source/main.tex#L1593) · Translation of the harmonic part

```lean
DiskDet.TripleAction.Paper.translation (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  DiskDet.ModeChange.TranslationTail.Formula (↑(DiskDet.TripleAction.Paper.paperModes A ha))
    (DiskDet.MobiusChart.second DiskDet.TripleAction.target) (DiskDet.ModeChange.boundaryCharge a)
    (DiskDet.ModeChange.speed (DiskDet.ModeChange.boundaryCharge a) a) (4 / a ^ 2 - 2)
```

```lean
DiskDet.TripleAction.Paper.paperModes_eq (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) :
  DiskDet.TripleAction.Paper.paperModes A ha = DiskDet.TripleAction.Palm.MarkLimit.Block.familyModes A ha
```

## [Lemma C.2](../source/main.tex#L1619) · Density of the harmonic projection

```lean
DiskDet.TripleAction.Paper.projected_density (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) (M : ℕ) :
  have q := DiskDet.ModeChange.boundaryCharge a;
  have μ := ↑(DiskDet.TripleAction.Paper.paperModes A ha);
  have s := DiskDet.ModeChange.speed q a;
  have r := 4 / a ^ 2 - 2;
  have Z := DiskDet.ModeChange.TranslationTail.expectedPower μ s r;
  (∀ (v : Fin (2 * M) → ℝ),
      MeasureTheory.Integrable
        (fun w =>
          DiskDet.ModeChange.TranslationTail.perimeterPower s r (w, v - DiskDet.SequenceLaw.firstModes (2 * M) w.1))
        μ) ∧
    Measurable Z ∧
      (∀ (v : DiskDet.ModeChange.Vec (2 * M)), 0 < Z v) ∧
        (MeasureTheory.Measure.map (fun w => DiskDet.SequenceLaw.firstModes (2 * M) w.1) μ =
            (DiskDet.Gaussian.modes q (DiskDet.ModeChange.center q a)).withDensity fun v => ENNReal.ofReal (Z v)) ∧
          ∀ (v u : DiskDet.ModeChange.Vec (2 * M)),
            |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * DiskDet.ModeChange.TranslationTail.boundaryNorm u
```

```lean
DiskDet.TripleAction.Paper.density_limit (A : DiskDet.Sobolev.SmoothBasis) {β : ℕ → ℝ} (hp : ∀ (i : ℕ), 0 < β i)
  (hs : ∀ (i : ℕ), β i < 2) (ht : Filter.Tendsto β Filter.atTop (nhds 2)) (M : ℕ) :
  TendstoLocallyUniformly
    (fun i =>
      DiskDet.ModeChange.TranslationTail.expectedPower (↑(DiskDet.TripleAction.Paper.paperModes A ⋯))
        (DiskDet.ModeChange.speed (DiskDet.ModeChange.boundaryCharge (β i)) (β i)) (4 / β i ^ 2 - 2))
    (DiskDet.ModeChange.TranslationTail.expectedPower (↑(DiskDet.TripleAction.Paper.paperModes A ⋯)) 2 (-1))
    Filter.atTop
```

## [Lemma C.3](../source/main.tex#L1654) · Conditional moment of a high mode

```lean
DiskDet.TripleAction.Paper.high_mode (A : DiskDet.Sobolev.SmoothBasis) {a : ℝ} (ha : a ∈ Set.Ioc 0 2) {j M n : ℕ}
  (hjn : j / 2 + 1 = n) (hMn : M < n) :
  have q := DiskDet.ModeChange.boundaryCharge a;
  have μ := ↑(DiskDet.TripleAction.Paper.paperModes A ha);
  have ξ := fun w =>
    DiskDet.ModeChange.TranslationTail.pairing
      (DiskDet.ModeChange.TranslationTail.projection DiskDet.ModeChange.TranslationTail.coeff n w)
      (DiskDet.HarmonicMass.mode j);
  MeasureTheory.Integrable (fun w => Real.cosh (ξ w)) μ ∧
    ∀ᵐ (w : DiskDet.ModeChange.TranslationTail.State) ∂μ,
      μ[fun v =>
            Real.cosh
              (ξ
                v)|MeasurableSpace.comap
              (DiskDet.ModeChange.TranslationTail.projection DiskDet.ModeChange.TranslationTail.coeff M) inferInstance]
          w ≤
        Real.exp ((1 / 2 + √2 * DiskDet.ModeChange.speed q a * (3 + |4 / a ^ 2 - 2|)) / q ^ 2)
```
