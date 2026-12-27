import DiskDet.StripTrace
import DiskDet.SemicircleZoom
import DiskDet.SobolevPotential

/-! Green potential along a semicircle of arbitrary radius. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open Real

variable {z w : ℂ} {r : ℝ}

theorem green_upper (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    zeroGreen (chart z) (chart w) = Real.log ‖conj w-z‖ - Real.log ‖w-z‖ := by
  have he := disk_covariance hz hw hne
  rw [kernel,singular,correction_eq hz.le,correction_eq hw.le,norm_sub_rev w z] at he
  rw [zeroGreen,norm_sub_rev w z]
  linarith only [he,chart_log hz.le hw.le hne]

theorem green_zoom (hr : 0 < r) (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    zeroGreen (chart (r*z)) (chart (r*w)) = zeroGreen (chart z) (chart w) := by
  have hr' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hz' : 0 < ((r:ℂ)*z).im := by simpa using mul_pos hr hz
  have hw' : 0 < ((r:ℂ)*w).im := by simpa using mul_pos hr hw
  have hn : conj w ≠ z := by
    intro h
    rw [← h,conj_im] at hz
    linarith
  rw [green_upper hz' hw' (mul_right_injective₀ hr' |>.ne hne),
    green_upper hz hw hne,map_mul,conj_ofReal,← mul_sub,← mul_sub,norm_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)),
    Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))]
  ring

theorem green_loc (x : ℝ) (hr : 0 < r) (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    zeroGreen (chart (loc x r z)) (chart (loc x r w)) = zeroGreen (chart z) (chart w) := by
  have hr' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hz' : 0 < ((r:ℂ)*z).im := by simpa using mul_pos hr hz
  have hw' : 0 < ((r:ℂ)*w).im := by simpa using mul_pos hr hw
  have hd := (mul_right_injective₀ hr' |>.ne hne)
  rw [← green_zoom hr hz hw hne,green_upper hz' hw' hd,
    green_upper (z := loc x r z) (w := loc x r w) (by rw [loc_im]; exact mul_pos hr hz) (by rw [loc_im]; exact mul_pos hr hw)
      (fun h => hd (add_left_cancel h))]
  simp [loc]

theorem arc_green_at (x : ℝ) (hr : 0 < r) (hz : 0 < z.im) :
    pinD ((zoom x hr).inv.act (chart z)) = avg x r (zeroGreen (chart z) ∘ chart) := by
  let v := (r:ℂ)⁻¹ * (z-x)
  have hv : 0 < v.im := by
    unfold v
    rw [← ofReal_inv]
    simpa using mul_pos (inv_pos.mpr hr) hz
  have he : loc x r v = z := by
    rw [loc,show (r:ℂ)*v = z-x from mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hr.ne') _,add_sub_cancel]
  have hc : (zoom x hr).inv.act (chart z) = chart v := by
    have hq := zoom_action x hr hv
    simp only [window,he] at hq
    rw [← hq,(zoom x hr).left (mem_ball_zero_iff.mpr (chart_lt hv))]
  rw [hc,pinD,avg,avg,intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  apply congrArg (Real.pi⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,arc_avoids 0 one_pos v] with θ hθ hn
  have ht := green_loc x hr hv (arch_pos 0 one_pos hθ) hn
  rw [he] at ht
  simpa [loc,circleMap] using ht.symm

end DiskDet.DiameterGreen
