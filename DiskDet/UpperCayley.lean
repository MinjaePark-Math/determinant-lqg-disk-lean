import DiskDet.SemicircleChart
import DiskDet.SobolevDisk
import Mathlib.MeasureTheory.Function.Jacobian

/-! The inverse half-plane charts with the real two-dimensional Jacobian. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


abbrev H : Set ℂ := {z | 0 < z.im}
abbrev f := CayleyKernel.f

theorem open_H : IsOpen H := isOpen_lt continuous_const continuous_im
theorem toDisk {w : ℂ} (hw : w ∈ H) : chart w ∈ D := mem_ball_zero_iff.mpr (chart_lt hw)

theorem no_pole {z : ℂ} (hz : z ∈ D) : 1-z ≠ 0 :=
  sub_ne_zero.mpr fun e => by
    have h := mem_ball_zero_iff.mp hz
    rw [← e,norm_one] at h
    exact lt_irrefl _ h

theorem toHalf {z : ℂ} (hz : z ∈ D) : f z ∈ H := by
  change 0 < (MobiusChart.cayley 1 z).im
  rw [MobiusChart.cayley_im, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_one]
  exact div_pos (by nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z])
    (normSq_pos.mpr (no_pole hz))

theorem left {z : ℂ} (hz : z ∈ D) : chart (f z) = z := by
  rw [chart,div_eq_iff (den (toHalf hz).le)]
  have hn := no_pole hz
  unfold f CayleyKernel.f MobiusChart.cayley
  field_simp
  ring

theorem right {w : ℂ} (hw : w ∈ H) : f (chart w) = w := inverse_chart (le_of_lt hw)

theorem smooth_f {z : ℂ} (hz : z ∈ D) : ContDiffAt ℂ ∞ f z :=
  contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).div
    (contDiffAt_const.sub contDiffAt_id) (no_pole hz))

theorem smooth_chart {w : ℂ} (hw : w ∈ H) : ContDiffAt ℂ ∞ chart w :=
  (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const) (den (le_of_lt hw))

theorem image_f : f '' D = H :=
  Subset.antisymm (image_subset_iff.mpr fun _ h => toHalf h) (fun _ hw => ⟨_,toDisk hw,right hw⟩)

theorem image_chart : chart '' H = D :=
  Subset.antisymm (image_subset_iff.mpr fun _ h => toDisk h) (fun _ hz => ⟨_,toHalf hz,left hz⟩)

def J (F : ℂ → ℂ) (z : ℂ) := ‖fderiv ℝ F z 1‖^2

theorem smooth_J {F : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℂ ∞ F z) :
    ContDiffAt ℝ ∞ (J F) z :=
  ((((h.restrict_scalars ℝ).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).norm_sq ℝ

theorem complex_deriv {F : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℂ ∞ F z) (v : ℂ) :
    fderiv ℝ F z v = v * deriv F z := by
  rw [((h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem J_eq {F : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℂ ∞ F z) : J F z = ‖deriv F z‖^2 := by
  rw [J,complex_deriv h,one_mul]

theorem jac_det {F : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℂ ∞ F z) :
    (fderiv ℝ F z).det = J F z := by
  rw [J_eq h]
  change LinearMap.det (fderiv ℝ F z).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,complex_deriv h,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]

theorem J_cancel {z : ℂ} (hz : z ∈ D) : J f z * J chart (f z) = 1 := by
  have he : chart ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact left hw
  have hd := ((smooth_chart (toHalf hz)).differentiableAt (by simp)).hasDerivAt.comp z
    ((smooth_f hz).differentiableAt (by simp)).hasDerivAt
  have h := hd.deriv
  rw [he.deriv_eq,deriv_id] at h
  rw [J_eq (smooth_f hz), J_eq (smooth_chart (toHalf hz)), mul_comm, ← mul_pow,
    ← norm_mul, ← h, norm_one,one_pow]

theorem change_area (g : ℂ → ℝ) :
    (∫ w in H, g w) = ∫ z in D, J f z * g (f z) := by
  have hd (z : ℂ) (hz : z ∈ D) : HasFDerivWithinAt f (fderiv ℝ f z) D z :=
    ((smooth_f hz).restrict_scalars ℝ).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn f D := fun _ hz _ hw he =>
    (left hz).symm.trans ((congrArg chart he).trans (left hw))
  rw [← image_f,integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hd hi]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  dsimp only
  rw [jac_det (smooth_f hz),J,abs_of_nonneg (sq_nonneg _),smul_eq_mul]

end DiskDet.Upper
