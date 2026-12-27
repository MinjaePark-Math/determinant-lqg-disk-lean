import DiskDet.FullField
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Local finiteness and bounded-below restrictions

The same one-dimensional tilt that controls the full-field limit shows that
every norm-bounded set has finite mass. Restricting the constant *before*
pushforward gives ordinary weak convergence of finite measures.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal ENNReal

namespace DiskDet.FullField
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Finite mass on every bounded set, without any local compactness assumption. -/
theorem bounded_mass (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    {μ : Measure E} [IsProbabilityMeasure μ] {v : ℝ≥0} (hG : μ.map χ = gaussianReal 0 v)
    (a : ℝ) {s : Set E} (hs : Bornology.IsBounded s) : law a c μ s < ∞ := by
  obtain ⟨R, hRpos, hR⟩ := hs.exists_pos_norm_le
  let F : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E => max 0 (R + 1 - ‖x‖)) (by fun_prop) (R + 1) (by
      intro x
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) (sub_le_self _ (norm_nonneg _)))
  have hF : Bornology.IsBounded (Function.support F) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨R + 1, fun x hx => ?_⟩
    change max 0 (R + 1 - ‖x‖) ≠ 0 at hx
    by_contra! h
    exact hx (max_eq_left (sub_nonpos.mpr h.le))
  refine (measure_mono ?_).trans_lt
    ((test_integrable χ hc hG a F hF).measure_ge_lt_top (show (0 : ℝ) < 1 by norm_num))
  intro x hx
  change 1 ≤ max 0 (R + 1 - ‖x‖)
  exact le_max_of_le_right (by linarith [hR x hx])

/-- The full field law itself is σ-finite, even without a measurable recovery
of the additive constant. -/
theorem sigmaFinite_law (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    {μ : Measure E} [IsProbabilityMeasure μ] {v : ℝ≥0} (hG : μ.map χ = gaussianReal 0 v)
    (a : ℝ) : SigmaFinite (law a c μ) := by
  letI : IsLocallyFiniteMeasure (law a c μ) :=
    ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos,
      bounded_mass χ hc hG a (Metric.isBounded_ball)⟩⟩
  infer_instance

/-- Restricting the constant to any set bounded below removes the infinite end. -/
theorem finite_constant_restrict {a : ℝ} (ha : 0 < a)
    {s : Set ℝ} (hs : BddBelow s) : IsFiniteMeasure ((constantMeasure a).restrict s) := by
  obtain ⟨R, hR⟩ := hs
  have hi : Integrable (fun x : ℝ => Real.exp (-a * x)) (volume.restrict s) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (R - 1)).mono_set
      (fun x hx => (sub_lt_self R one_pos).trans_le (hR hx))
  rw [constantMeasure, restrict_withDensity' s]
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr hi

/-- The restriction is on the product space, before adding the constant. -/
def restrictedLaw {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : BddBelow s)
    (c : E) (μ : ProbabilityMeasure E) : FiniteMeasure E :=
  ⟨(μ.toMeasure.prod ((constantMeasure a).restrict s)).map
    (fun z => z.1 + z.2 • c), by
      letI := finite_constant_restrict ha hs
      infer_instance⟩

private theorem restricted_integral {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : BddBelow s)
    (c : E) (μ : ProbabilityMeasure E) (F : E →ᵇ ℝ) :
    (∫ x, F x ∂(restrictedLaw ha hs c μ).toMeasure) =
      ∫ t, ∫ x, F (x + t • c) ∂μ.toMeasure ∂(constantMeasure a).restrict s := by
  letI := finite_constant_restrict ha hs
  change (∫ x, F x ∂(μ.toMeasure.prod ((constantMeasure a).restrict s)).map
    (fun z => z.1 + z.2 • c)) = _
  rw [integral_map (by fun_prop) F.continuous.aestronglyMeasurable]
  apply integral_prod_symm
  exact (F.compContinuous ⟨fun z : E × ℝ => z.1 + z.2 • c, by fun_prop⟩).integrable _

/-- The observation following Theorem `thm:unrestricted`. This also applies to
arbitrary bounded-below Borel sets, and does not require Gaussianity. -/
theorem restricted_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto μs l (𝓝 μ)) {a : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : BddBelow s) (c : E) :
    Tendsto (fun i => restrictedLaw ha hs c (μs i)) l (𝓝 (restrictedLaw ha hs c μ)) := by
  letI := finite_constant_restrict ha hs
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  simp_rw [restricted_integral]
  apply tendsto_integral_filter_of_norm_le_const
  · have hm : StronglyMeasurable (fun z : E × ℝ => F (z.1 + z.2 • c)) :=
      (F.continuous.comp (show Continuous (fun z : E × ℝ => z.1 + z.2 • c) by fun_prop)).stronglyMeasurable
    exact Eventually.of_forall fun _ => hm.integral_prod_left'.aestronglyMeasurable
  · refine ⟨‖F‖, Eventually.of_forall fun i => ae_of_all _ fun t => ?_⟩
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => F.norm_coe_le_norm _) |>.trans
      (by simp)
  · exact ae_of_all _ fun t => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (F.compContinuous ⟨fun x => x + t • c, by fun_prop⟩)

end
end DiskDet.FullField
