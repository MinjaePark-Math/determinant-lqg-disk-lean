import DiskDet.StripPinError
import DiskDet.StripFamilyShift

/-! Quantitative orthogonality of the cutoff lateral field to the radial process. -/
open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

variable (A : SmoothBasis) {x r s : ℝ}

theorem truncate_at_one (x : ℝ) (hr : 0 < r) :
    |avg x r (truncated 0 1) - log (max 1 |x|)| ≤ r := by
  have h := avg_pin_error x hr
  have e : avg x r pin = 2 * avg x r (truncated 0 1) := by
    rw [← avg_mul]
    simp [truncated]
    rfl
  rw [e,pin,Complex.norm_real,Real.norm_eq_abs,abs_le] at h
  rw [abs_le]
  constructor <;> linarith

theorem truncate_error (x : ℝ) (hr : 0 < r) (hs : 0 < s) :
    |avg x r (truncated 0 s) - log (max s |x|)| ≤ r/s := by
  have h := scale_trunc hs (x/s) 0 (div_pos hr hs) one_pos
  rw [mul_div_cancel₀ _ hs.ne',mul_zero,mul_one,mul_div_cancel₀ _ hs.ne'] at h
  have he : max s |x| = s * max 1 |x/s| := by
    rw [abs_div,abs_of_pos hs, mul_max_of_nonneg _ _ hs.le,mul_one,mul_div_cancel₀ _ hs.ne']
  rw [h,he,log_mul hs.ne' (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne',
    add_sub_add_left_eq_sub]
  exact truncate_at_one _ (div_pos hr hs)

theorem residual_error (hx : x ≠ 0) (hr : 0 < r) (t : ℝ) :
    |covariance (difference A x r) (radial A t) freeSource| ≤ 2*(r/exp t + r) := by
  rw [difference,covariance_sub_left (fullMean_mem A _ _) (fullMean_mem A _ _)
      (radial_memLp A t),radial,covariance_sub_right (fullMean_mem A _ _) (mean_memLp A _) (mean_memLp A _),
    covariance_sub_right (fullMean_mem A _ _) (mean_memLp A _) (mean_memLp A _),
    meanAt,meanAt,exp_zero,general_cov A x 0 hr (exp_pos t),general_cov A x 0 hr one_pos,
    full_mixed_cov A (abs_pos.mpr hx) (exp_pos _),full_mixed_cov A (abs_pos.mpr hx) one_pos,abs_le]
  have h := abs_le.mp (truncate_error x hr (exp_pos t))
  have hh := abs_le.mp (truncate_at_one x hr)
  constructor <;> linarith

end DiskDet.DiameterGreen
