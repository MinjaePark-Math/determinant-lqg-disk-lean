import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Integrating the additive constant (Theorem `thm:unrestricted`, part (iii))

The measure of the constant mode has density exp(-a t) on the whole real line.
An exponential tilt of a single real Gaussian observable gives an integrable
bound even when the test function has bounded but noncompact support.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace DiskDet.FullField
noncomputable section

/-- Measure of the constant mode at squared boundary charge `a`. -/
def constantMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun t : ℝ => ENNReal.ofReal (Real.exp (-a * t)))

instance (a : ℝ) : SigmaFinite (constantMeasure a) := by
  unfold constantMeasure
  infer_instance

/-- A Gaussian tail is integrable even at the infinite end of the constant measure. -/
theorem integrable_envelope (a C : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => C * Real.exp (-b * t ^ 2)) (constantMeasure a) := by
  unfold constantMeasure
  rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2) * Real.exp (-a * t)) volume := by
    refine ((integrable_exp_neg_mul_sq (show 0 < b / 2 by positivity)).const_mul
      (Real.exp (a ^ 2 / (2 * b)))).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hb' : 0 < 2 * b := by positivity
    rw [← sub_le_iff_le_add, le_div_iff₀ hb']
    nlinarith only [sq_nonneg (b * t + a)]
  simpa only [mul_assoc] using h.const_mul C

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The product law of the centered field and the constant, pushed forward by addition.
The vector `c` is the constant function one in the field space. -/
def law (a : ℝ) (c : E) (μ : Measure E) : Measure E :=
  (μ.prod (constantMeasure a)).map (fun z => z.1 + z.2 • c)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tilt_majorant (F : E →ᵇ ℝ) (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    {A : ℝ} (hA : ∀ y, F y ≠ 0 → |χ y| ≤ A) (s t : ℝ) (x : E) :
    ‖F (x + t • c)‖ ≤
      (‖F‖ * Real.exp ((A ^ 2 + s ^ 2) / 2 + s * t)) * Real.exp (s * χ x) := by
  by_cases hx : F (x + t • c) = 0
  · rw [hx, norm_zero]
    positivity
  have ht := hA _ hx
  rw [map_add, map_smul, hc, smul_eq_mul, mul_one] at ht
  have hsq := sq_le_sq.mpr (ht.trans (le_abs_self A))
  rw [mul_assoc, ← Real.exp_add]
  refine (F.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) ?_)
  apply Real.one_le_exp_iff.mpr
  nlinarith only [hsq, sq_nonneg (χ x + t + s)]

/-- The one-dimensional marginal controls arbitrary bounded continuous field tests
supported in a strip. No dimension-dependent bound on the norm of the field is used. -/
theorem gaussian_envelope (F : E →ᵇ ℝ) (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    {A : ℝ} (hA : ∀ y, F y ≠ 0 → |χ y| ≤ A)
    {μ : Measure E} [IsProbabilityMeasure μ] {v : ℝ≥0} {V : ℝ}
    (hχ : μ.map χ = gaussianReal 0 v) (hv : (v : ℝ) ≤ V) (t : ℝ) :
    (∫ x, ‖F (x + t • c)‖ ∂μ) ≤
      (‖F‖ * Real.exp (A ^ 2 / 2)) * Real.exp (-((1 + V)⁻¹ / 2) * t ^ 2) := by
  let b := (1 + V)⁻¹
  let s := -b * t
  have hV : 0 < 1 + V := by linarith [v.coe_nonneg]
  have hb : (1 + V) * b ^ 2 = b := by
    rw [sq, ← mul_assoc, show (1 + V) * b = 1 from mul_inv_cancel₀ hV.ne', one_mul]
  have hmg : mgf χ μ s = Real.exp ((v : ℝ) * s ^ 2 / 2) := by
    rw [mgf_gaussianReal hχ, zero_mul, zero_add]
  have hi : Integrable (fun x => Real.exp (s * χ x)) μ :=
    mgf_pos_iff.mp (hmg.symm ▸ Real.exp_pos _)
  have hF : Integrable (fun x => F (x + t • c)) μ :=
    (F.compContinuous ⟨fun x => x + t • c, by fun_prop⟩).integrable μ
  refine (integral_mono hF.norm (hi.const_mul _) (tilt_majorant F χ hc hA s t)).trans ?_
  rw [integral_const_mul]
  change _ * mgf χ μ s ≤ _
  rw [hmg, mul_assoc ‖F‖, mul_assoc ‖F‖ (Real.exp (A ^ 2 / 2)), ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hst : (1 + V) * s ^ 2 = b * t ^ 2 := by rw [show s = -b * t from rfl, mul_pow, neg_sq, ← mul_assoc, hb]
  have hst' : s * t = -(b * t ^ 2) := by unfold s; ring
  change _ ≤ A ^ 2 / 2 + -(b / 2) * t ^ 2
  nlinarith only [hst, hst', mul_le_mul_of_nonneg_right hv (sq_nonneg s)]

private theorem norm_char_zero_mean (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal 0 v) t‖ = Real.exp (-(v : ℝ) * t ^ 2 / 2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  simp [← Complex.ofReal_pow, neg_div]

private theorem exists_good_frequency (ν : ProbabilityMeasure ℝ) :
    ∃ t : ℝ, t ≠ 0 ∧ 0 < ‖charFun ν.toMeasure t‖ := by
  have h : Tendsto (charFun ν.toMeasure) (𝓝 0) (𝓝 (charFun ν.toMeasure 0)) := by
    simp_rw [show charFun ν.toMeasure = fun t : ℝ =>
      ∫ x, Complex.exp ((t : ℂ) * (x : ℝ) * Complex.I) ∂ν.toMeasure from
        funext charFun_apply_real]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun _ => by fun_prop
    · refine ⟨1, Eventually.of_forall fun t => ae_of_all _ fun x => ?_⟩
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · exact ae_of_all _ fun x =>
        (show Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * (x : ℝ) * Complex.I))
          by fun_prop).continuousAt.tendsto
  have hp : 0 < ‖charFun ν.toMeasure 0‖ := by simp [charFun_zero, Measure.real]
  have he := (h.norm.eventually_const_lt hp).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and he).exists
  exact ⟨t, ht, ht'⟩

variable {ι : Type*} {l : Filter ι}

/-- Weak convergence of real centered Gaussian laws forces an eventual bound on their
variances. The limiting law need not be given with any identification. -/
theorem eventual_variance_bound {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto νs l (𝓝 ν)) (v : ι → ℝ≥0)
    (hν : ∀ i, (νs i).toMeasure = gaussianReal 0 (v i)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ i in l, (v i : ℝ) ≤ V := by
  obtain ⟨t, ht, hp⟩ := exists_good_frequency ν
  have hlim : Tendsto (fun i => ‖charFun (νs i).toMeasure t‖) l
      (𝓝 ‖charFun ν.toMeasure t‖) := by
    simp_rw [charFun_eq_integral_innerProbChar]
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
      (BoundedContinuousFunction.innerProbChar t)).norm
  let d := ‖charFun ν.toMeasure t‖ / 2
  have hd : 0 < d := half_pos hp
  refine ⟨max 0 (-2 * Real.log d / t ^ 2), le_max_left _ _, ?_⟩
  filter_upwards [hlim.eventually_const_lt (half_lt_self hp)] with i hi
  rw [hν i, norm_char_zero_mean] at hi
  have hi' := (Real.log_lt_iff_lt_exp hd).mpr hi
  apply le_max_of_le_right
  rw [le_div_iff₀ (sq_pos_of_ne_zero ht)]
  linarith

variable [SecondCountableTopology E]

private theorem shifted_integrable (a : ℝ) (c : E) (F : E →ᵇ ℝ) {μ : Measure E}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Integrable g (constantMeasure a))
    (hdom : ∀ t : ℝ, (∫ x, ‖F (x + t • c)‖ ∂μ) ≤ g t) :
    Integrable (fun z : E × ℝ => F (z.1 + z.2 • c)) (μ.prod (constantMeasure a)) := by
  have hm : StronglyMeasurable (fun z : E × ℝ => F (z.1 + z.2 • c)) :=
      (F.continuous.comp (show Continuous (fun z : E × ℝ => z.1 + z.2 • c) by fun_prop)).stronglyMeasurable
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · exact ae_of_all _ fun t =>
      (F.compContinuous ⟨fun x => x + t • c, by fun_prop⟩).integrable _
  · refine hg.mono' hm.norm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hdom t

private theorem integral_law (a : ℝ) (c : E) (F : E →ᵇ ℝ) {μ : Measure E}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Integrable g (constantMeasure a))
    (hdom : ∀ t : ℝ, (∫ x, ‖F (x + t • c)‖ ∂μ) ≤ g t) :
    (∫ y, F y ∂law a c μ) = ∫ t, ∫ x, F (x + t • c) ∂μ ∂constantMeasure a := by
  rw [law, integral_map (by fun_prop) F.continuous.aestronglyMeasurable]
  exact integral_prod_symm _ (shifted_integrable a c F hg hdom)

/-- The full field is integrable against every bounded continuous test of bounded
support. This rules out using the default value of a divergent Bochner integral. -/
theorem test_integrable (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    {μ : Measure E} [IsProbabilityMeasure μ] {v : ℝ≥0} (hG : μ.map χ = gaussianReal 0 v)
    (a : ℝ) (F : E →ᵇ ℝ) (hs : Bornology.IsBounded (Function.support F)) :
    Integrable (⇑F) (law a c μ) := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  have hA : ∀ y, F y ≠ 0 → |χ y| ≤ ‖χ‖ * R := fun y hy =>
    (Real.norm_eq_abs _).symm.le.trans ((χ.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg _)))
  rw [law, integrable_map_measure F.continuous.aestronglyMeasurable (by fun_prop)]
  exact shifted_integrable a c F (integrable_envelope _ _ (by positivity))
    (gaussian_envelope F χ hc hA hG le_rfl)

/-- Theorem `thm:unrestricted` (iii), for a general normed realization.
The constant mode is independent with density exp(-a t), where a is the squared
target boundary charge. Only one normalized projection of the centered fields
needs to be Gaussian. The uniform bound and the estimate at the limit are derived. -/
theorem integral_tendsto [l.IsCountablyGenerated] [l.NeBot]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto μs l (𝓝 μ)) (χ : E →L[ℝ] ℝ) {c : E} (hc : χ c = 1)
    (hG : ∀ i, ∃ v : ℝ≥0, (μs i).toMeasure.map χ = gaussianReal 0 v)
    (a : ℝ) (F : E →ᵇ ℝ) (hs : Bornology.IsBounded (Function.support F)) :
    Tendsto (fun i => ∫ y, F y ∂law a c (μs i).toMeasure) l
      (𝓝 (∫ y, F y ∂law a c μ.toMeasure)) := by
  choose v hv using hG
  obtain ⟨V, hV, he⟩ := eventual_variance_bound
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h χ.continuous) v hv
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  have hA : ∀ y, F y ≠ 0 → |χ y| ≤ ‖χ‖ * R := fun y hy =>
    (Real.norm_eq_abs _).symm.le.trans ((χ.le_opNorm y).trans
      (mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg _)))
  let g := fun t : ℝ => (‖F‖ * Real.exp ((‖χ‖ * R) ^ 2 / 2)) *
      Real.exp (-((1 + V)⁻¹ / 2) * t ^ 2)
  have hg : Integrable g (constantMeasure a) := integrable_envelope _ _ (by positivity)
  have hdom : ∀ᶠ i in l, ∀ t : ℝ, (∫ x, ‖F (x + t • c)‖ ∂(μs i).toMeasure) ≤ g t := by
    filter_upwards [he] with i hi
    exact gaussian_envelope F χ hc hA (hv i) hi
  let Ft (t : ℝ) := F.compContinuous ⟨fun x => x + t • c, by fun_prop⟩
  have htarget : ∀ t : ℝ, (∫ x, ‖F (x + t • c)‖ ∂μ.toMeasure) ≤ g t := by
    intro t
    apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (BoundedContinuousFunction.comp norm lipschitzWith_one_norm (Ft t)))
    exact hdom.mono fun i hi => hi t
  rw [integral_law a c F hg htarget]
  have heq : (fun i => ∫ y, F y ∂law a c (μs i).toMeasure) =ᶠ[l]
      (fun i => ∫ t, ∫ x, F (x + t • c) ∂(μs i).toMeasure ∂constantMeasure a) :=
    hdom.mono fun _ hi => integral_law a c F hg hi
  apply Tendsto.congr' heq.symm
  apply tendsto_integral_filter_of_dominated_convergence g _ _ hg
  · exact ae_of_all _ fun t =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (Ft t)
  · have hm : StronglyMeasurable (fun z : E × ℝ => F (z.1 + z.2 • c)) :=
      (F.continuous.comp (show Continuous (fun z : E × ℝ => z.1 + z.2 • c) by fun_prop)).stronglyMeasurable
    exact Eventually.of_forall fun _ => hm.integral_prod_left'.aestronglyMeasurable
  · exact hdom.mono fun i hi => ae_of_all _ fun t =>
      (norm_integral_le_integral_norm _).trans (hi t)

end
end DiskDet.FullField
