import DiskDet.StripCovariance
import DiskDet.StripIndependence

/-! Dilation of semicircle averages centered by their radial component. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {b r s : ℝ} (A : SmoothBasis)

theorem scale_trunc (hb : 0 < b) (x y : ℝ) (_hr : 0 < r) (hs : 0 < s) :
    avg (b*x) (b*r) (truncated (b*y) (b*s)) =
      Real.log b + avg x r (truncated y s) := by
  rw [← avg_const x r (Real.log b),← avg_add (good_const x r _) (good_trunc x r y hs)]
  rw [avg,avg]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  have he : ((↑(b*y):ℂ) - circleMap (↑(b*x)) (b*r) θ) =
      b * ((y:ℂ) - circleMap x r θ) := by
    simp [circleMap]
    ring
  simp only [truncated]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    ← mul_max_of_nonneg _ _ hb.le,Real.log_mul hb.ne' (hs.trans_le (le_max_left _ _)).ne']

def priceShift (b x r : ℝ) := avg (b*x) (b*r) correction - avg x r correction - Real.log b

theorem scale_cov (hb : 0 < b) (x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    covariance (fullMean A (b*x) (b*r)) (fullMean A (b*y) (b*s)) freeSource =
      covariance (fullMean A x r) (fullMean A y s) freeSource +
        priceShift b x r + priceShift b y s := by
  rw [general_cov A _ _ (mul_pos hb hr) (mul_pos hb hs),general_cov A _ _ hr hs,
    scale_trunc hb _ _ hr hs,priceShift,priceShift]
  ring

def difference (x r : ℝ) := fullMean A x r - fullMean A 0 |x|

theorem difference_cov (hb : 0 < b) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : 0 < r) (hs : 0 < s) :
    covariance (difference A (b*x) (b*r)) (difference A (b*y) (b*s)) freeSource =
      covariance (difference A x r) (difference A y s) freeSource := by
  have he (u v r s : ℝ) :
      covariance (difference A u r) (difference A v s) freeSource =
        covariance (fullMean A u r) (fullMean A v s) freeSource -
        covariance (fullMean A u r) (fullMean A 0 |v|) freeSource -
        (covariance (fullMean A 0 |u|) (fullMean A v s) freeSource -
        covariance (fullMean A 0 |u|) (fullMean A 0 |v|) freeSource) := by
    unfold difference
    rw [covariance_sub_left (fullMean_mem _ _ _) (fullMean_mem _ _ _)
        ((fullMean_mem _ _ _).sub (fullMean_mem _ _ _)),
      covariance_sub_right (fullMean_mem _ _ _) (fullMean_mem _ _ _) (fullMean_mem _ _ _),
      covariance_sub_right (fullMean_mem _ _ _) (fullMean_mem _ _ _) (fullMean_mem _ _ _)]
  have h := abs_pos.mpr hx
  have g := abs_pos.mpr hy
  have e (u : ℝ) : fullMean A 0 |b*u| = fullMean A (b*0) (b*|u|) := by
    rw [mul_zero,abs_mul,abs_of_pos hb]
  rw [he,he,e,e,scale_cov A hb x y hr hs,scale_cov A hb x 0 hr g,
    scale_cov A hb 0 y h hs,scale_cov A hb 0 0 h g]
  ring

end DiskDet.DiameterGreen
