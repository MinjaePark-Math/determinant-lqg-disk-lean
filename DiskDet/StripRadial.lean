import DiskDet.StripDiskLaw

/-! A fixed-time estimate for the radius of a three-dimensional Gaussian.
The center may depend on time. The estimate is uniform in the drift. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Real
namespace Radius

abbrev Point := ℝ × ℝ × ℝ

def size (z : Point) := √(z.1^2 + z.2.1^2 + z.2.2^2)

def factor (a : ℝ) (z : Point) : ℝ≥0∞ := ENNReal.ofReal (exp (-(a/2) * size z))

theorem factor_meas (a : ℝ) : Measurable (factor a) := by
  unfold factor size
  fun_prop

theorem factor_le_one {a : ℝ} (ha : 0 ≤ a) (z : Point) : factor a z ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)))

def line (x : ℝ) := ENNReal.ofReal (exp (-|x| / 6))

theorem line_meas : Measurable line := by unfold line; fun_prop

def budget := ∫⁻ x, line x

theorem budget_finite : budget ≠ ∞ := by
  have hi : Integrable (fun x : ℝ => exp (-|x| / 6)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
    apply IntegrableOn.union
    · refine (integrableOn_exp_mul_Iic (show (0:ℝ) < 1/6 by norm_num) 0).congr_fun ?_
        measurableSet_Iic
      intro x hx
      dsimp only
      rw [abs_of_nonpos (show x ≤ 0 from hx)]
      congr 1
      ring
    · refine (integrableOn_exp_mul_Ioi (show (-1/6:ℝ) < 0 by norm_num) 0).congr_fun ?_
        measurableSet_Ioi
      intro x hx
      dsimp only
      rw [abs_of_pos (show 0 < x from hx)]
      congr 1
      ring
  unfold budget line
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem product_bound {a : ℝ} (ha : 1 ≤ a) (z : Point) :
    factor a z ≤ line z.1 * (line z.2.1 * line z.2.2) := by
  have h1 : |z.1| ≤ size z := by
    rw [size, ← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg z.2.1,sq_nonneg z.2.2])
  have h2 : |z.2.1| ≤ size z := by
    rw [size, ← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg z.1,sq_nonneg z.2.2])
  have h3 : |z.2.2| ≤ size z := by
    rw [size, ← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg z.1,sq_nonneg z.2.1])
  unfold factor line
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) ((abs_nonneg _).trans h1)]))

def decay (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (√((k:ℝ)+1))⁻¹

theorem line_bound (m : ℝ) {v : ℝ≥0} {k : ℕ} (hv : (k:ℝ)+1 ≤ v) :
    (∫⁻ x, line x ∂gaussianReal m v) ≤ decay k * budget := by
  have hp : 0 < (v:ℝ) := by linarith [(show (0:ℝ) ≤ k by positivity)]
  have hpi : (k:ℝ)+1 ≤ 2 * π * v :=
    hv.trans (le_mul_of_one_le_left hp.le (by linarith [Real.pi_gt_three]))
  rw [gaussianReal_of_var_ne_zero _ (by exact_mod_cast hp.ne'),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) line_meas,
    budget,← lintegral_const_mul _ line_meas]
  apply lintegral_mono
  intro x
  change gaussianPDF m v x * line x ≤ decay k * line x
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  unfold gaussianPDF decay
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_def]
  exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt hpi))

def law (m : ℝ) (v : ℝ≥0) : Measure Point :=
  (gaussianReal m v).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))

def bound (k : ℕ) := (1 + budget)^3 * (decay k)^3

theorem radial_bound (m : ℝ) {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (v : ℝ≥0)
    (hv : 2 * (k:ℝ) ≤ v) : (∫⁻ z, factor a z ∂law m v) ≤ bound k := by
  by_cases hk : k = 0
  · subst k
    haveI : IsProbabilityMeasure (law m v) := by unfold law; infer_instance
    refine (lintegral_mono (μ := law m v) (factor_le_one (show 0 ≤ a by linarith))).trans ?_
    simp only [bound,decay,Nat.cast_zero,zero_add,sqrt_one,inv_one,ENNReal.ofReal_one,
      one_pow,mul_one,lintegral_const,measure_univ]
    exact one_le_pow₀ (show (1:ℝ≥0∞) ≤ 1 + budget by simp)
  have hx : (k:ℝ)+1 ≤ v := by
    have hh : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  refine (lintegral_mono (μ := law m v) (product_bound ha)).trans ?_
  unfold law
  rw [lintegral_prod_mul (g := fun z : ℝ × ℝ => line z.1 * line z.2) line_meas.aemeasurable
    ((line_meas.comp measurable_fst).mul (line_meas.comp measurable_snd)).aemeasurable,
    lintegral_prod_mul line_meas.aemeasurable line_meas.aemeasurable]
  refine (mul_le_mul' (line_bound m hx) (mul_le_mul' (line_bound 0 hx) (line_bound 0 hx)) ).trans ?_
  rw [← mul_assoc,← pow_two, ← pow_succ, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le _) (by simp : budget ≤ 1 + budget) 3) (zero_le _)

end Radius
end DiskDet.TripleAction.Strip
