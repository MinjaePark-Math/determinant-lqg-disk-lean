import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import DiskDet.Gaussian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! # Reweighting and reconstructing the boundary

The boundary field has a positive density relative to a reference law. The first
part gives exact identities of measures, allowing arbitrary measurable boundary
observations. The second part identifies the charge classes separated by the
carrier-dimension formula. The identification of that formula for GMC is a
geometric input. Finally, weak limits commute with reconstruction for independent
boundary and interior laws on second-countable metric spaces.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace DiskDet.Boundary

section ChangeOfMeasure

variable {X I B J : Type*} [MeasurableSpace X] [MeasurableSpace I]
  [MeasurableSpace B] [MeasurableSpace J]

/-- Divide a nonnegative density by its total mass. -/
noncomputable def normalize (μ : Measure X) (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  u x / ∫⁻ y, u y ∂μ

/-- Normalization is valid for any strictly positive, finite integral. -/
theorem normalize_isProbability (μ : Measure X) {u : X → ℝ≥0∞}
    (hu : Measurable u) (hzero : (∫⁻ y, u y ∂μ) ≠ 0) (htop : (∫⁻ y, u y ∂μ) ≠ ⊤) :
    IsProbabilityMeasure (μ.withDensity (normalize μ u)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [normalize, div_eq_mul_inv]
  rw [lintegral_mul_const _ hu, ENNReal.mul_inv_cancel hzero htop]

/-- The density M^r / E[M^r] with r = 4/γ² − 2, for the pre-normalization
boundary length M of the three-marked disk. -/
noncomputable def perimeterBias (μ : Measure X) (M : X → ℝ≥0) (γ : ℝ) : X → ℝ≥0∞ :=
  normalize μ (fun x => ((M x ^ (4 / γ^2 - 2) : ℝ≥0) : ℝ≥0∞))

private theorem measurable_perimeterBias (μ : Measure X) {M : X → ℝ≥0}
    (h : Measurable M) (γ : ℝ) : Measurable (perimeterBias μ M γ) := by
  unfold perimeterBias normalize
  fun_prop

/-- The target perimeter bias is a probability density when its moment lies
strictly between zero and infinity. -/
theorem perimeterBias_isProbability (μ : Measure X) {M : X → ℝ≥0}
    (hm : Measurable M) (γ : ℝ)
    (hzero : (∫⁻ x, ((M x ^ (4/γ^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ 0)
    (htop : (∫⁻ x, ((M x ^ (4/γ^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ ⊤) :
    IsProbabilityMeasure (μ.withDensity (perimeterBias μ M γ)) :=
  normalize_isProbability μ (by fun_prop) hzero htop

/-- Applying the target/source density ratio to the biased source gives the
target boundary law. The source density need only be finite and positive a.e. -/
theorem ratio_reweights (μ : Measure X) {s t : X → ℝ≥0∞}
    (hs : Measurable s) (ht : Measurable t)
    (hpos : ∀ᵐ x ∂μ, s x ≠ 0) (hfin : ∀ᵐ x ∂μ, s x ≠ ⊤) :
    (μ.withDensity s).withDensity (fun x => t x / s x) = μ.withDensity t := by
  rw [← withDensity_mul μ hs (ht.div hs)]
  apply withDensity_congr_ae
  filter_upwards [hpos, hfin] with x hx hy
  exact ENNReal.mul_div_cancel hx hy

/-- Change between the two actual normalized mass powers, where the two raw
perimeters may be different observations of the same harmonic field. -/
theorem perimeterBias_reweights (μ : Measure X) (M₀ M₁ : X → ℝ≥0) (γ₀ γ₁ : ℝ)
    (hm₀ : Measurable M₀) (hm₁ : Measurable M₁) (hpos : ∀ᵐ x ∂μ, 0 < M₀ x)
    (hmass₀ : (∫⁻ x, ((M₀ x ^ (4/γ₀^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ 0)
    (hmass_top : (∫⁻ x, ((M₀ x ^ (4/γ₀^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ ⊤) :
    (μ.withDensity (perimeterBias μ M₀ γ₀)).withDensity
        (fun x => perimeterBias μ M₁ γ₁ x / perimeterBias μ M₀ γ₀ x) =
      μ.withDensity (perimeterBias μ M₁ γ₁) := by
  apply ratio_reweights
  · exact measurable_perimeterBias μ hm₀ γ₀
  · exact measurable_perimeterBias μ hm₁ γ₁
  · filter_upwards [hpos] with x hx
    apply (ENNReal.div_pos_iff.mpr ⟨?_, hmass_top⟩).ne'
    change ((M₀ x ^ (4/γ₀^2-2) : ℝ≥0) : ℝ≥0∞) ≠ 0
    exact ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos hx).ne'
  · exact ae_of_all _ fun _ => ENNReal.div_ne_top ENNReal.coe_ne_top hmass₀

/-- A deterministic change of raw boundary-length convention cancels from
the mass-power bias, including for a negative exponent. -/
theorem perimeterBias_rescale (μ : Measure X) (M : X → ℝ≥0) (hm : Measurable M)
    (γ : ℝ) (k : ℝ≥0) (hk : 0 < k) :
    perimeterBias μ (fun x => k * M x) γ = perimeterBias μ M γ := by
  funext x
  unfold perimeterBias normalize
  simp only [NNReal.mul_rpow, ENNReal.coe_mul]
  rw [lintegral_const_mul _ (by fun_prop)]
  apply ENNReal.mul_div_mul_left _ _ _ ENNReal.coe_ne_top
  exact ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos hk).ne'

/-- Unit-perimeter normalization of the raw boundary measure. -/
noncomputable def unitPerimeter (ν : Measure X) : Measure X := (ν univ)⁻¹ • ν

/-- The deterministic length conversion used on approach to criticality drops
out on every boundary arc, hence from the whole unit-perimeter measure. -/
theorem unitPerimeter_rescale (ν : Measure X) (k : ℝ≥0∞) (h0 : k ≠ 0) (ht : k ≠ ⊤) :
    unitPerimeter (k • ν) = unitPerimeter ν := by
  ext s hs
  simp only [unitPerimeter, Measure.smul_apply, smul_eq_mul]
  simpa only [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using
    ENNReal.mul_div_mul_left (ν s) (ν univ) h0 ht

/-- The same length conversion translates the reconstructed Weyl field by a
constant. The background and chaos parameters in this identity are independent
of the target precision of the bulk field. -/
theorem harmonic_offset_rescale (M k : ℝ) (hM : 0 < M) (hk : 0 < k)
    (γ Q X S : ℝ) :
    (X + γ*S - (2/γ)*Real.log (k*M)) / Q =
      (X + γ*S - (2/γ)*Real.log M) / Q - 2/(γ*Q)*Real.log k := by
  rw [Real.log_mul hk.ne' hM.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The normalized interior likelihood leaves the entire independent boundary
law fixed, including the perimeter observed jointly with the harmonic field. -/
theorem retained_boundary (μ : Measure X) [SFinite μ] (ν : Measure I) [SFinite ν]
    {w : I → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (ν.withDensity w)] :
    ((μ.prod ν).withDensity (fun p => w p.2)).map Prod.fst = μ := by
  rw [← prod_withDensity_right hw, Measure.map_fst_prod, measure_univ, one_smul]

/-- Exact factorization of the two likelihoods on the latent boundary/bulk
pair, for the interior determinant likelihood at any fixed cutoff. -/
theorem split_weight (μ : Measure X) [SFinite μ] (ν : Measure I) [SFinite ν]
    {s t : X → ℝ≥0∞} {w : I → ℝ≥0∞}
    (hs : Measurable s) (ht : Measurable t) (hw : Measurable w)
    (hpos : ∀ᵐ x ∂μ, s x ≠ 0) (hfin : ∀ᵐ x ∂μ, s x ≠ ⊤) :
    ((μ.withDensity s).prod ν).withDensity (fun p => (t p.1 / s p.1) * w p.2) =
      (μ.withDensity t).prod (ν.withDensity w) := by
  rw [← prod_withDensity (ht.div hs) hw, ratio_reweights μ hs ht hpos hfin]

/-- Push forward the reweighted pair by the target boundary reconstruction and
a finite collection of interior coordinates. This accepts a separate verification
of the finite-coordinate law, independent of the boundary calculation. -/
theorem reconstructed_joint_law (μ : Measure X) [SFinite μ]
    (ν : Measure I) [SFinite ν] {s t : X → ℝ≥0∞} {w : I → ℝ≥0∞}
    (hs : Measurable s) (ht : Measurable t) (hw : Measurable w)
    (hpos : ∀ᵐ x ∂μ, s x ≠ 0) (hfin : ∀ᵐ x ∂μ, s x ≠ ⊤)
    {reconstruct : X → B} (hr : Measurable reconstruct)
    {coordinates : I → J} (hc : Measurable coordinates)
    {target : Measure J} (hlaw : (ν.withDensity w).map coordinates = target) :
    (((μ.withDensity s).prod ν).withDensity (fun p => (t p.1 / s p.1) * w p.2)).map
        (Prod.map reconstruct coordinates) =
      ((μ.withDensity t).map reconstruct).prod target := by
  rw [split_weight μ ν hs ht hw hpos hfin, ← Measure.map_prod_map _ _ hr hc, hlaw]

/-- The combined cutoff law of Theorem 3.2, for a supplied chart law for the
boundary field, its two raw lengths, and the target reconstruction. This uses
the actual product Gaussian, the anomaly power with matter exponent, and the
normalized ratio of the two raw-length biases. It also applies with a separate
near-critical boundary parameter and a supercritical interior charge. -/
theorem finite_disk_transfer (μ : Measure X) [SFinite μ]
    {N : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ < 25) (hc₁ : c₁ < 25) (M₀ M₁ : X → ℝ≥0)
    (γ₀ γ₁ : ℝ) (hm₀ : Measurable M₀) (hm₁ : Measurable M₁)
    (hpos : ∀ᵐ x ∂μ, 0 < M₀ x)
    (hmass₀ : (∫⁻ x, ((M₀ x ^ (4/γ₀^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ 0)
    (hmass_top : (∫⁻ x, ((M₀ x ^ (4/γ₀^2-2) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ ⊤)
    {reconstruct : X → B} (hr : Measurable reconstruct) :
    let p := Real.sqrt ((25-c₀)/6)
    let q := Real.sqrt ((25-c₁)/6)
    let ρ₀ := perimeterBias μ M₀ γ₀
    let ρ₁ := perimeterBias μ M₁ γ₁
    let w := fun x : Fin N → ℝ => ENNReal.ofReal
      ((q/p)^N * Gaussian.anomaly x ^ ((c₀-c₁)/2))
    (((μ.withDensity ρ₀).prod (Gaussian.modes p 0)).withDensity
      (fun z => (ρ₁ z.1 / ρ₀ z.1) * w z.2)).map (Prod.map reconstruct id) =
      ((μ.withDensity ρ₁).map reconstruct).prod (Gaussian.modes q 0) := by
  intro p q ρ₀ ρ₁ w
  have hs : Measurable ρ₀ := measurable_perimeterBias μ hm₀ γ₀
  have ht : Measurable ρ₁ := measurable_perimeterBias μ hm₁ γ₁
  have hw : Measurable w := by dsimp [w, Gaussian.anomaly, Gaussian.energy]; fun_prop
  letI : IsProbabilityMeasure (Gaussian.modes p (0 : Fin N → ℝ)) := by
    unfold Gaussian.modes
    infer_instance
  letI : IsProbabilityMeasure (Gaussian.modes q (0 : Fin N → ℝ)) := by
    unfold Gaussian.modes
    infer_instance
  rw [← prod_withDensity (ht.div hs) hw, perimeterBias_reweights μ M₀ M₁ γ₀ γ₁ hm₀ hm₁
    hpos hmass₀ hmass_top, Gaussian.finite_matter_weight hc₀ hc₁,
    ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]

omit [MeasurableSpace B] in
/-- A boundary-density change alone preserves all almost sure properties of
the source observation, including its original carrier dimension. -/
theorem original_observable_retained (μ : Measure X) (w : X → ℝ≥0∞)
    {observation : X → B} {p : B → Prop} (h : ∀ᵐ x ∂μ, p (observation x)) :
    ∀ᵐ x ∂μ.withDensity w, p (observation x) :=
  (withDensity_absolutelyContinuous μ w).ae_le h

end ChangeOfMeasure

/-- Infimum of Hausdorff dimensions of measurable full-mass carriers. For a
Borel space this is the definition of d(ℓ) in the manuscript. -/
noncomputable def fullMassDimension {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : ℝ≥0∞ :=
  sInf {d | ∃ s : Set X, MeasurableSet s ∧ μ sᶜ = 0 ∧ dimH s = d}

/-- Positive absolute-continuity changes preserve the infimum itself. -/
theorem fullMassDimension_congr {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    {μ ν : Measure X} (hμ : μ ≪ ν) (hν : ν ≪ μ) :
    fullMassDimension μ = fullMassDimension ν := by
  unfold fullMassDimension
  congr 1
  ext d
  constructor
  · rintro ⟨s, hs, hzero, hd⟩
    exact ⟨s, hs, hν hzero, hd⟩
  · rintro ⟨s, hs, hzero, hd⟩
    exact ⟨s, hs, hμ hzero, hd⟩

/-- Invert the harmonic reconstruction in the marked chart. The same constant
is subtracted at every spatial point and the two unshifted functions vanish at
the chart origin. -/
theorem recover_boundary_field {D : Type*} (o : D) (X S : D → ℝ)
    (hX : X o = 0) (hS : S o = 0) (Q γ shift : ℝ) (hQ : Q ≠ 0) :
    let h := fun z => (X z + γ * S z - shift) / Q
    (fun z => Q * (h z - h o) - γ * S z) = X := by
  dsimp
  funext z
  rw [hX, hS]
  field_simp
  ring

/-- The Hausdorff dimension predicted for a full-perimeter carrier in the
three-mark chart, expressed directly in terms of matter charge. -/
noncomputable def carrierDimension (c : ℝ) : ℝ :=
  if c < 1 then
    let Q := Real.sqrt ((25 - c) / 6)
    1 - (Q - Real.sqrt (Q ^ 2 - 4)) ^ 2 / 4
  else 0

private theorem subcritical_parameter (c : ℝ) (hc : c < 1) :
    let Q := Real.sqrt ((25 - c) / 6)
    let γ := Q - Real.sqrt (Q^2 - 4)
    0 < γ ∧ γ < 2 ∧ γ * (2 * Q - γ) = 4 := by
  let Q := Real.sqrt ((25 - c) / 6)
  change 0 < Q - Real.sqrt (Q^2 - 4) ∧ _ ∧ _
  have hQsq : Q^2 = (25-c)/6 := Real.sq_sqrt (by linarith)
  have hQnonneg : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ : 2 < Q := by nlinarith
  have hdis : 0 ≤ Q^2-4 := by linarith
  have hRsq := Real.sq_sqrt hdis
  have hR := Real.sqrt_nonneg (Q^2-4)
  constructor
  · nlinarith only [hQ, hRsq, hR, sq_nonneg (Q - Real.sqrt (Q^2-4))]
  constructor
  · change Q - Real.sqrt (Q^2-4) < 2
    nlinarith only [hQ, hRsq, hR, sq_nonneg (Q - 2 - Real.sqrt (Q^2-4))]
  · change (Q - Real.sqrt (Q^2 - 4)) * (2 * Q - (Q - Real.sqrt (Q^2 - 4))) = 4
    nlinarith only [hRsq]

/-- The inequalities required by the three-insertion disk moment formula hold
at every subcritical charge, including when the perimeter bias has negative power. -/
theorem subcritical_moment_conditions {c : ℝ} (hc : c < 1) :
    let Q := Real.sqrt ((25 - c) / 6)
    let γ := Q - Real.sqrt (Q^2 - 4)
    0 < γ ∧ γ < Q ∧ Q - 3 * γ / 2 < min (2 / γ) (Q - γ) ∧
      (2 * Q - 3 * γ) / γ = 4 / γ^2 - 2 := by
  let Q := Real.sqrt ((25 - c) / 6)
  let γ := Q - Real.sqrt (Q^2 - 4)
  obtain ⟨hpos, htwo, heq⟩ := subcritical_parameter c hc
  change 0 < γ at hpos
  change γ < 2 at htwo
  change γ * (2 * Q - γ) = 4 at heq
  change 0 < γ ∧ γ < Q ∧ Q - 3 * γ / 2 < min (2 / γ) (Q - γ) ∧ _
  have hsq : γ^2 < 4 := by nlinarith
  have hlt : γ < Q := by
    by_contra! h
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr h)]
  refine ⟨hpos, hlt, lt_min ((lt_div_iff₀ hpos).mpr (by nlinarith [sq_pos_of_pos hpos]))
    (by linarith), ?_⟩
  change (2 * Q - 3 * γ) / γ = 4 / γ^2 - 2
  field_simp
  nlinarith [congrArg (fun t : ℝ => γ * t) heq]

theorem carrierDimension_nonneg (c : ℝ) : 0 ≤ carrierDimension c := by
  by_cases hc : c < 1
  · obtain ⟨hpos, htwo, _⟩ := subcritical_parameter c hc
    simp only [carrierDimension, if_pos hc]
    nlinarith
  · simp [carrierDimension, hc]

/-- The dimension formula takes equal values exactly at equal charges or
in the common critical-boundary regime. The disk theorem uses this for c<25. -/
theorem carrierDimension_eq_iff (c d : ℝ) :
    carrierDimension c = carrierDimension d ↔ c = d ∨ (1 ≤ c ∧ 1 ≤ d) := by
  constructor
  · intro he
    by_cases hc : c < 1 <;> by_cases hd : d < 1
    · left
      let Q := Real.sqrt ((25-c)/6)
      let R := Real.sqrt ((25-d)/6)
      let a := Q - Real.sqrt (Q^2-4)
      let b := R - Real.sqrt (R^2-4)
      obtain ⟨ha, _, hQa⟩ := subcritical_parameter c hc
      obtain ⟨hb, _, hRb⟩ := subcritical_parameter d hd
      change 0 < a at ha
      change 0 < b at hb
      change a * (2 * Q - a) = 4 at hQa
      change b * (2 * R - b) = 4 at hRb
      simp only [carrierDimension, if_pos hc, if_pos hd] at he
      change 1 - a^2 / 4 = 1 - b^2 / 4 at he
      have hab : a = b := by nlinarith only [ha, hb, he]
      rw [← hab] at hRb
      have heq : 2*Q-a = 2*R-a := mul_left_cancel₀ ha.ne' (hQa.trans hRb.symm)
      have hQR : Q = R := by linarith
      have hQ : Q^2 = (25-c)/6 := Real.sq_sqrt (by linarith)
      have hR : R^2 = (25-d)/6 := Real.sq_sqrt (by linarith)
      rw [hQR] at hQ
      linarith
    · obtain ⟨ha, hlt, _⟩ := subcritical_parameter c hc
      simp only [carrierDimension, if_pos hc, if_neg hd] at he
      exfalso
      nlinarith only [ha, hlt, he]
    · obtain ⟨ha, hlt, _⟩ := subcritical_parameter d hd
      simp only [carrierDimension, if_neg hc, if_pos hd] at he
      exfalso
      nlinarith only [ha, hlt, he]
    · exact Or.inr ⟨le_of_not_gt hc, le_of_not_gt hd⟩
  · rintro (rfl | ⟨hc, hd⟩)
    · rfl
    · simp [carrierDimension, not_lt.mpr hc, not_lt.mpr hd]

/-- Distinct subcritical dimensions, or one zero and one positive dimension,
give mutually singular laws on the actual observation space once the measurable
carrier-dimension statistic is known to take its respective almost sure values. -/
theorem separated_boundary_laws {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    {D : X → ℝ} (hD : Measurable D) {c d : ℝ} (hdiff : c ≠ d)
    (hsub : c < 1 ∨ d < 1)
    (hμ : ∀ᵐ x ∂μ, D x = carrierDimension c) (hν : ∀ᵐ x ∂ν, D x = carrierDimension d) :
    μ.MutuallySingular ν := by
  have hne : carrierDimension c ≠ carrierDimension d := by
    intro he
    obtain h | ⟨h, h'⟩ := (carrierDimension_eq_iff c d).mp he
    · exact hdiff h
    · rcases hsub with hsub | hsub <;> linarith
  refine ⟨D ⁻¹' {carrierDimension d}, hD (measurableSet_singleton _), ?_, ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    exact hμ.mono fun x hx he => hne (hx.symm.trans he)
  · rw [measure_eq_zero_iff_ae_notMem]
    exact hν.mono fun x hx he => he hx

/-- Classification of equality of probability laws, from the carrier-dimension
formula and the prescribed common critical boundary law. A law can record both
the harmonic field and perimeter, with D acting on its perimeter coordinate. -/
theorem boundary_law_eq_iff {X : Type*} [MeasurableSpace X]
    (P : ℝ → ProbabilityMeasure X) {D : X → ℝ} (hD : Measurable D)
    (hdim : ∀ c < 25, ∀ᵐ x ∂(P c).toMeasure, D x = carrierDimension c)
    (hcommon : ∀ a b : ℝ, 1 ≤ a → a < 25 → 1 ≤ b → b < 25 → P a = P b)
    {c d : ℝ} (hc : c < 25) (hd : d < 25) :
    P c = P d ↔ c = d ∨ (1 ≤ c ∧ 1 ≤ d) := by
  constructor
  · intro he
    by_contra h
    push_neg at h
    have hsub : c < 1 ∨ d < 1 := by
      by_cases h' : 1 ≤ c
      · exact Or.inr (h.2 h')
      · exact Or.inl (lt_of_not_ge h')
    have hs := separated_boundary_laws _ _ hD h.1 hsub (hdim c hc) (hdim d hd)
    rw [he, Measure.MutuallySingular.self_iff] at hs
    exact IsProbabilityMeasure.ne_zero _ hs
  · rintro (rfl | ⟨h₁, h₂⟩)
    · rfl
    · exact hcommon c d h₁ hc h₂ hd

/-- Equality of the *reconstructed* disk observations has the same charge
criterion when the boundary data can be read measurably from the observation.
The mixed source already has the target bulk law ν on both sides. -/
theorem retained_disk_eq_iff {X I B : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace B]
    (P : ℝ → ProbabilityMeasure X) (ν : ProbabilityMeasure I)
    {D : X → ℝ} (hD : Measurable D)
    (hdim : ∀ c < 25, ∀ᵐ x ∂(P c).toMeasure, D x = carrierDimension c)
    (hcommon : ∀ a b : ℝ, 1 ≤ a → a < 25 → 1 ≤ b → b < 25 → P a = P b)
    {observe : X × I → B} (ho : Measurable observe)
    {recover : B → X} (hr : Measurable recover)
    (hinv : ∀ a < 25, recover ∘ observe =ᵐ[(P a).toMeasure.prod ν.toMeasure] Prod.fst)
    {c d : ℝ} (hc : c < 25) (hd : d < 25) :
    ((P c).toMeasure.prod ν.toMeasure).map observe =
      ((P d).toMeasure.prod ν.toMeasure).map observe ↔ c = d ∨ (1 ≤ c ∧ 1 ≤ d) := by
  rw [← boundary_law_eq_iff P hD hdim hcommon hc hd]
  constructor
  · intro h
    have marginal (a : ℝ) (ha : a < 25) :
        (((P a).toMeasure.prod ν.toMeasure).map observe).map recover = (P a).toMeasure := by
      rw [Measure.map_map hr ho, Measure.map_congr (hinv a ha), Measure.map_fst_prod,
        measure_univ, one_smul]
    apply Subtype.ext
    exact (marginal c hc).symm.trans ((congrArg (Measure.map recover) h).trans (marginal d hd))
  · intro h
    rw [h]

section WeakLimit

variable {X I B : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace I] [PseudoMetrizableSpace I] [SecondCountableTopology I]
  [MeasurableSpace I] [BorelSpace I] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]

/-- The two limiting parameters can advance together along any filter.
The two marginal convergence hypotheses here correspond to the independently
sampled boundary and interior components. -/
theorem joint_reconstruction_limit {ι : Type*} {L : Filter ι}
    (boundary : ι → ProbabilityMeasure X) (interior : ι → ProbabilityMeasure I)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure I}
    (hb : Tendsto boundary L (𝓝 μ)) (hi : Tendsto interior L (𝓝 ν))
    {observe : X × I → B} (ho : Continuous observe) :
    Tendsto (fun n => ((boundary n).prod (interior n)).map ho.measurable.aemeasurable) L
      (𝓝 ((μ.prod ν).map ho.measurable.aemeasurable)) := by
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ ho
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hb.prodMk_nhds hi)

end WeakLimit
end DiskDet.Boundary
