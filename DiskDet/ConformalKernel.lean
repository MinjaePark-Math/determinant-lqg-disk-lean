import DiskDet.HarmonicKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Conformal change of harmonic covariance in Proposition 2.3 -/

open scoped ComplexConjugate
namespace DiskDet.HarmonicKernel
noncomputable section

def automorphism (u a z : ℂ) := u * ((z-a)/(1-conj a*z))

private theorem denom {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha hz.le
  exact sub_ne_zero.mpr fun he => by rw [← he, norm_one] at h; exact lt_irrefl _ h

theorem log_derivative_automorphism {u a z : ℂ} (hu : ‖u‖ = 1)
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    Real.log ‖deriv (automorphism u a) z‖ = K z a - K a a / 2 := by
  have hh := (((hasDerivAt_id' z).sub_const a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (denom ha hz)).const_mul u
  have hd : HasDerivAt (automorphism u a) (u * ((1-a*conj a)/(1-conj a*z)^2)) z := by
    convert hh using 1
    ring
  have h : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [hd.deriv, norm_mul, hu, one_mul, norm_div, norm_pow, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, Complex.ofReal_one, log_derivative ha hz]

private theorem identity {u a z w : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - automorphism u a z * conj (automorphism u a w) =
    ((1 - a * conj a) * (1-z*conj w)) / ((1 - conj a*z)*(1-a*conj w)) := by
  have hu' : u * conj u = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  have hw' : 1-a*conj w ≠ 0 := by
    simpa using denom (a := conj a) (z := conj w) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])
  simp only [automorphism, map_mul, map_div₀, map_sub, map_one, starRingEnd_self_apply]
  rw [mul_mul_mul_comm u _ (conj u) _, hu', one_mul]
  have hn := mul_ne_zero (denom ha hz) hw'
  rw [div_mul_div_comm, eq_div_iff hn, sub_mul, div_mul_cancel₀ _ hn]
  ring

theorem kernel_transport {u a z w : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    K (automorphism u a z) (automorphism u a w) = K z w - K z a - K a w + K a a := by
  have hn {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖1 - x * conj y‖ ≠ 0 := by
    rw [mul_comm x]
    exact norm_ne_zero_iff.mpr (denom hy hx)
  unfold K
  rw [identity hu ha hz hw, norm_div, norm_mul, norm_mul, mul_comm (conj a) z,
    Real.log_div (mul_ne_zero (hn ha ha) (hn hz hw)) (mul_ne_zero (hn hz ha) (hn ha hw)),
    Real.log_mul (hn ha ha) (hn hz hw), Real.log_mul (hn hz ha) (hn ha hw)]
  ring

/-- Subtracting the value at the image of zero removes both one-variable terms. -/
theorem centered_kernel {u a z w : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    let ψ := automorphism u a
    K (ψ z) (ψ w) - K (ψ z) (ψ 0) - K (ψ 0) (ψ w) + K (ψ 0) (ψ 0) = K z w := by
  have h : ‖(0 : ℂ)‖ < 1 := by simp
  dsimp only
  rw [kernel_transport hu ha hz hw, kernel_transport hu ha hz h, kernel_transport hu ha h hw,
    kernel_transport hu ha h h]
  simp [K]
  ring

end
end DiskDet.HarmonicKernel
