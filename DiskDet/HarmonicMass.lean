import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # The area masses of the real harmonic modes on the disk

A mode of degree n has unit Dirichlet energy in the paper's normalization.
Its unnormalized planar area integral of the square is π/(n(n+1)).
Here the measure is two-dimensional Lebesgue measure on the complex plane.
-/
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Real
noncomputable section
namespace DiskDet.HarmonicMass

/-- Frequency n = k+1 has cosine index 2k and sine index 2k+1. -/
def mode (j : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) *
    (if j % 2 = 0 then (z ^ (j / 2 + 1)).re else (z ^ (j / 2 + 1)).im)

theorem harmonic (j : ℕ) (s : Set ℂ) : HarmonicOnNhd (mode j) s := by
  intro x _
  have h : AnalyticAt ℂ (fun z : ℂ => z ^ (j / 2 + 1)) x := analyticAt_id.pow _
  unfold mode
  by_cases he : j % 2 = 0
  · simp only [if_pos he]
    exact h.harmonicAt_re.const_smul (c := Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)))
  · simp only [if_neg he]
    exact h.harmonicAt_im.const_smul (c := Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)))

theorem continuous_mode (j : ℕ) : Continuous (mode j) := by
  unfold mode
  split <;> fun_prop

theorem integrable_product (i j : ℕ) :
    IntegrableOn (fun z => mode i z * mode j z) (Metric.ball (0 : ℂ) 1) :=
  ((continuous_mode i).mul (continuous_mode j)).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1) |>.mono_set Metric.ball_subset_closedBall

theorem polar_power (p : ℝ × ℝ) (n : ℕ) :
    Complex.polarCoord.symm p ^ n =
      (p.1 ^ n : ℝ) * Complex.exp (((n : ℝ) * p.2 : ℝ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, mul_pow,
    ← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc]

private def angular (j : ℕ) (t : ℝ) :=
  if j % 2 = 0 then Real.cos (((j / 2 + 1 : ℕ) : ℝ) * t)
  else Real.sin (((j / 2 + 1 : ℕ) : ℝ) * t)

private theorem mode_polar (j : ℕ) (p : ℝ × ℝ) :
    mode j (Complex.polarCoord.symm p) =
      Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) * (p.1 ^ (j / 2 + 1) * angular j p.2) := by
  simp only [mode, polar_power, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, angular, mul_ite]

private theorem angular_square (j : ℕ) :
    ∫ t in Ioo (-π) π, angular j t ^ 2 = π := by
  let n : ℕ := j / 2 + 1
  have hn : (n : ℝ) ≠ 0 := by unfold n; positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π)]
  by_cases h : j % 2 = 0
  · simp only [angular, if_pos h]
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t ^ 2) hn,
      integral_cos_sq, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, smul_eq_mul]
    field_simp
    ring
  · simp only [angular, if_neg h]
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hn,
      integral_sin_sq, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, smul_eq_mul]
    field_simp
    ring

private theorem radial_square (n : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (2*n + 1) = 1 / (2 * ((n : ℝ) + 1)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem radial_angular (j : ℕ) :
    let n := j / 2 + 1
    (∫ z in Metric.ball (0 : ℂ) 1, mode j z ^ 2) =
      (2 / (n : ℝ)) *
      (∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1)) * (∫ t in Ioo (-π) π, angular j t ^ 2) := by
  intro n
  let f : ℝ → ℝ := (Iio 1).indicator (fun r => 2 / (n : ℝ) * r ^ (2 * n + 1))
  let g : ℝ → ℝ := fun t => angular j t ^ 2
  rw [← integral_indicator measurableSet_ball,
    ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, f p.1 * g p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 ↔ p.1 < 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hpos]
      by_cases h : p.1 < 1
      · simp only [f, g, Set.indicator_of_mem (hmem.mpr h),
          Set.indicator_of_mem (show p.1 ∈ Iio 1 from h), mode_polar, smul_eq_mul, mul_pow]
        rw [Real.sq_sqrt (by positivity), pow_succ _ (2 * n), mul_comm 2 n, pow_mul]
        unfold n
        ring
      · simp only [f, Set.indicator_of_notMem (mt hmem.mp h),
          Set.indicator_of_notMem (show p.1 ∉ Iio 1 from h), smul_zero, zero_mul]
    _ = _ := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul]
      unfold f g
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul]

/-- The exact squared area norm of every mode. -/
theorem mode_mass (j : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1, mode j z ^ 2) =
      π / ((((j / 2 : ℕ) : ℝ) + 1) * (((j / 2 : ℕ) : ℝ) + 2)) := by
  rw [radial_angular, angular_square, radial_square, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem sum_one_parity (M : ℕ) :
    HasSum (fun k : ℕ => π / (((M : ℝ) + k + 1) * (M + k + 2))) (π / (M + 1)) := by
  have hs (N : ℕ) : (∑ k ∈ Finset.range N, π / (((M : ℝ) + k + 1) * (M + k + 2))) =
      π / (M + 1) - π / (M + N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ,
        show (M : ℝ) + (N + 1) + 1 = M + N + 2 by ring]
      field_simp
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
  simp_rw [hs]
  have ht : Tendsto (fun N : ℕ => (M : ℝ) + N + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by
      change (n : ℝ) ≤ M + n + 1
      linarith [Nat.cast_nonneg (α := ℝ) M]) tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := π / ((M : ℝ) + 1))).sub
    ((tendsto_const_nhds (x := π)).div_atTop ht)

/-- Exact tail sum, with two real coordinates at each frequency. -/
theorem tail_sum (M : ℕ) :
    HasSum (fun j : ℕ => ∫ z in Metric.ball (0 : ℂ) 1, mode (j + 2 * M) z ^ 2)
      (2 * π / (M + 1)) := by
  simp_rw [mode_mass]
  rw [mul_div_assoc, two_mul (π / ((M : ℝ) + 1))]
  apply HasSum.even_add_odd
  · convert sum_one_parity M using 1
    funext k
    rw [show (2 * k + 2 * M) / 2 = M + k by omega, Nat.cast_add]
  · convert sum_one_parity M using 1
    funext k
    rw [show (2 * k + 1 + 2 * M) / 2 = M + k by omega, Nat.cast_add]

theorem summable_mode_mass :
    Summable (fun j => ∫ z in Metric.ball (0 : ℂ) 1, mode j z ^ 2) := by
  simpa using (tail_sum 0).summable

/-- Zero extension of a continuous function restricted to the disk gives
an element of planar L². No boundary condition is imposed. -/
theorem plane_mem (f : ℂ → ℝ) (hf : Continuous f) :
    MemLp ((Metric.ball (0 : ℂ) 1).indicator f) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_ball,
    memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    Metric.ball_subset_closedBall

def plane (f : ℂ → ℝ) (hf : Continuous f) : Lp ℝ 2 (volume : Measure ℂ) :=
  (plane_mem f hf).toLp _

theorem plane_ae (f : ℂ → ℝ) (hf : Continuous f) :
    plane f hf =ᵐ[volume] (Metric.ball (0 : ℂ) 1).indicator f :=
  (plane_mem f hf).coeFn_toLp

open scoped RealInnerProductSpace in
theorem plane_inner (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ⟪plane f hf, plane g hg⟫ = ∫ z in Metric.ball (0 : ℂ) 1, f z * g z := by
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [plane_ae f hf, plane_ae g hg] with z hz hz'
  rw [RCLike.inner_apply', hz, hz']
  by_cases h : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [h]

theorem plane_norm_sq (f : ℂ → ℝ) (hf : Continuous f) :
    ‖plane f hf‖ ^ 2 = ∫ z in Metric.ball (0 : ℂ) 1, f z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  simp only [sq]

def planeMode (j : ℕ) : Lp ℝ 2 (volume : Measure ℂ) := plane (mode j) (continuous_mode j)

theorem planeMode_norm_sq (j : ℕ) :
    ‖planeMode j‖ ^ 2 = ∫ z in Metric.ball (0 : ℂ) 1, mode j z ^ 2 :=
  plane_norm_sq _ _

theorem plane_summable : Summable (fun j => ‖planeMode j‖ ^ 2) := by
  simp_rw [planeMode_norm_sq]
  exact summable_mode_mass

/-- In particular a continuous inclusion of planar L² into the dual of the
Dirichlet form domain preserves square summability of the disk modes. -/
theorem summable_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Lp ℝ 2 (volume : Measure ℂ) →L[ℝ] E) :
    Summable (fun j => ‖T (planeMode j)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (plane_summable.mul_left (‖T‖ ^ 2))
  intro j
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (planeMode j)) 2

end DiskDet.HarmonicMass
