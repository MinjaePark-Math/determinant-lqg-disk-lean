import DiskDet.MobiusChart
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-! # The half-plane covariance after the Cayley transformation (Lemma B.1)
These identities concern the off-diagonal kernels. Averaging the pinned field
as a random distribution is a separate analytic step. -/
open Complex
open scoped ComplexConjugate
namespace DiskDet.CayleyKernel
noncomputable section

def f := MobiusChart.cayley 1

def offset (z : ℂ) : ℝ :=
  Real.log 2 - 2 * Real.log (max ‖1 - z‖ ‖1 + z‖)

def pinned (x y : ℂ) : ℝ :=
  -Real.log ‖x - y‖ - Real.log ‖x - conj y‖ +
    2 * Real.log (max 1 ‖x‖) + 2 * Real.log (max 1 ‖y‖)

private theorem den {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hz; exact lt_irrefl _ hz

theorem derivative {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt f (2 * I / (1-z)^2) z := by
  have hh := (((hasDerivAt_id' z).const_add 1).div
    ((hasDerivAt_id' z).const_sub 1) (den hz)).const_mul I
  convert hh using 1
  ring

theorem log_offset {z : ℂ} (hz : ‖z‖ < 1) :
    Real.log ‖deriv f z‖ - 2 * Real.log (max 1 ‖f z‖) = offset z := by
  have h := norm_pos_iff.mpr (den hz)
  have hn : ‖f z‖ = ‖1 + z‖ / ‖1 - z‖ := by
    rw [f, MobiusChart.cayley, norm_mul, norm_I, one_mul, norm_div]
  have hm : max 1 ‖f z‖ = max ‖1 - z‖ ‖1 + z‖ / ‖1 - z‖ := by
    rw [hn, ← max_div_div_right h.le, div_self h.ne']
  rw [(derivative hz).deriv, norm_div, norm_mul, norm_I, mul_one, norm_ofNat, norm_pow,
    Real.log_div (by norm_num) (pow_ne_zero _ h.ne'), Real.log_pow, hm,
    Real.log_div (lt_of_lt_of_le h (le_max_left _ _)).ne' h.ne', offset]
  norm_num
  ring

private theorem diff {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    f z - f w = (2 * I * (z-w)) / ((1-z)*(1-w)) := by
  unfold f MobiusChart.cayley
  field_simp [den hz, den hw]
  ring

private theorem reflected {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    f z - conj (f w) = (2 * I * (1-z*conj w)) / ((1-z)*(1-conj w)) := by
  have hw' : ‖conj w‖ < 1 := by rwa [norm_conj]
  simp only [f, MobiusChart.cayley, map_mul, map_div₀, map_add, map_sub, map_one, conj_I]
  field_simp [den hz, den hw']
  ring

private theorem log_diff {z w x : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hx : x ≠ 0) :
    Real.log ‖2 * I * x / ((1-z)*(1-w))‖ =
      Real.log 2 + Real.log ‖x‖ - Real.log ‖1-z‖ - Real.log ‖1-w‖ := by
  have a := norm_ne_zero_iff.mpr (den hz)
  have b := norm_ne_zero_iff.mpr (den hw)
  have c := norm_ne_zero_iff.mpr hx
  rw [norm_div, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, norm_mul,
    Real.log_div (mul_ne_zero (by norm_num) c) (mul_ne_zero a b),
    Real.log_mul (by norm_num) c, Real.log_mul a b]
  ring

theorem covariance {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    pinned (f z) (f w) = -Real.log ‖z-w‖ - Real.log ‖1-z*conj w‖ - offset z - offset w := by
  have hw' : ‖conj w‖ < 1 := by rwa [norm_conj]
  have hs : 1 - z * conj w ≠ 0 := den (by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw'.le)
  have hc : ‖1 - conj w‖ = ‖1 - w‖ := by
    simpa using norm_conj (1 - w)
  have hd (x : ℂ) (h : ‖x‖ < 1) :
      Real.log ‖deriv f x‖ = Real.log 2 - 2 * Real.log ‖1-x‖ := by
    rw [(derivative h).deriv, norm_div, norm_mul, norm_I, mul_one, norm_ofNat, norm_pow,
      Real.log_div (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr (den h))), Real.log_pow]
    norm_num
  rw [pinned, diff hz hw, reflected hz hw, log_diff hz hw (sub_ne_zero.mpr hne),
    log_diff hz hw' hs, hc, ← log_offset hz, ← log_offset hw, hd _ hz, hd _ hw]
  ring

/-- Both logarithms have zero average on the boundary, also when the
other argument lies on the same circle and there is a logarithmic pole. -/
theorem boundary_average {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.circleAverage (fun w : ℂ =>
      -Real.log ‖z-w‖ - Real.log ‖1-z*conj w‖) 0 1 = 0 := by
  have hav : Real.circleAverage (fun w : ℂ => Real.log ‖w - z‖) 0 1 = 0 := by
    rcases hz.eq_or_lt with he | hl
    · exact circleAverage_log_norm_sub_const₁ he
    · exact circleAverage_log_norm_sub_const₀ hl
  calc
    _ = Real.circleAverage ((-2 : ℝ) • (fun w : ℂ => Real.log ‖w-z‖)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro w hw
      simp only [abs_one, mem_sphere_iff_norm, sub_zero] at hw
      have h : ‖1-z*conj w‖ = ‖w-z‖ := by
        have hc : w * conj w = 1 := by
          simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        calc
          _ = ‖(w-z)*conj w‖ := by rw [sub_mul, hc]
          _ = _ := by rw [norm_mul, norm_conj, hw, mul_one]
      simp only [Pi.smul_apply, smul_eq_mul, h, norm_sub_rev z w]
      ring
    _ = 0 := by rw [Real.circleAverage_smul, hav, smul_zero]

end
end DiskDet.CayleyKernel
