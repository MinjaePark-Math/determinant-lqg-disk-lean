import DiskDet.TwoCharge
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The harmonic covariance series and the zero-mode substitution in Section 2. -/
open MeasureTheory
open scoped ComplexConjugate ENNReal
namespace DiskDet.HarmonicKernel
noncomputable section

def K (z w : ℂ) : ℝ := -2 * Real.log ‖1 - z * conj w‖

/-- Degree zero contributes zero by the field division convention. The two
products in degree n are the cosine and sine covariance contributions. -/
theorem covariance_series {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => (2 / (n : ℝ)) *
      ((z^n).re * (w^n).re + (z^n).im * (w^n).im)) (K z w) := by
  have hn : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw.le
  have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hn)).mul_left 2
  simp only [Complex.neg_re, Complex.log_re, Complex.div_natCast_re, mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  convert h using 1
  · funext n
    ring
  · unfold K
    ring

theorem diagonal {a : ℂ} (ha : ‖a‖ < 1) : K a a = -2 * Real.log (1-‖a‖^2) := by
  have h : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  unfold K
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]

theorem log_derivative {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    Real.log ((1-‖a‖^2) / ‖1 - conj a * z‖^2) = K z a - K a a / 2 := by
  have hn : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hz.le
  have h : 1 - conj a * z ≠ 0 := sub_ne_zero.mpr fun he => by
    rw [← he, norm_one] at hn
    exact lt_irrefl _ hn
  have h' : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [diagonal ha, Real.log_div h'.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr h)), Real.log_pow,
    mul_comm (conj a) z, K]
  norm_num
  ring

/-- Change of the infinite constant law under u ↦ u - Y(a)/q - K(a,a)/2.
The factor is the Gaussian translation likelihood at t = -q. -/
theorem translate_constant {q : ℝ} (hq : 0 < q) (y k : ℝ) :
    (TwoCharge.constantLaw q).map (fun u => u - y/q - k/2) =
      ENNReal.ofReal (Real.exp (-q*y - q^2*k/2)) • TwoCharge.constantLaw q := by
  let t := fun u : ℝ => u - y/q - k/2
  have hm : Measurable t := by unfold t; fun_prop
  have he : (volume : Measure ℝ).map t = volume := by
    have eq : t = fun u => u + (-(y/q) - k/2) := by funext u; unfold t; ring
    rw [eq]
    exact (measurePreserving_add_right volume _).map_eq
  let f := fun u : ℝ => ENNReal.ofReal (Real.exp (-(q^2)*u))
  let a := ENNReal.ofReal (Real.exp (-q*y - q^2*k/2))
  have hf : Measurable f := by unfold f; fun_prop
  have hprod : (fun u => a * f u) ∘ t = f := by
    funext u
    simp only [Function.comp_apply, a, f, t, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hd := SequenceLaw.map_density_comp volume hm
    (show Measurable (fun u => a * f u) from measurable_const.mul hf)
  rw [he, hprod] at hd
  change (volume.withDensity f).map t = a • volume.withDensity f
  rw [← hd]
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    lintegral_const_mul _ hf]

end
end DiskDet.HarmonicKernel
