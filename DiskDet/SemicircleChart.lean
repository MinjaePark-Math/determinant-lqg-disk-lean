import DiskDet.SemicircleEnergy
import DiskDet.HarmonicKernel

/-! # Disk pinning in semicircle coordinates

Here the constant mode is removed on the unit circle of the disk. The
one-point correction in half-plane coordinates is different from the one
for pinning on the unit semicircle. -/
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle

def chart (z : ℂ) := (z - Complex.I) / (z + Complex.I)

def correction (z : ℂ) := pin (z + Complex.I) - log 2

theorem correction_cont : Continuous correction :=
  (pin_cont.comp (continuous_id.add continuous_const)).sub continuous_const

variable {z w : ℂ} {r s x y : ℝ}

theorem den_lb (hz : 0 ≤ z.im) : 1 ≤ ‖z + Complex.I‖ := by
  have h := Complex.im_le_norm (z + Complex.I)
  simp only [Complex.add_im,Complex.I_im] at h
  linarith

theorem den (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (den_lb hz))

theorem correction_eq (hz : 0 ≤ z.im) :
    correction z = 2 * log ‖z + Complex.I‖ - log 2 := by
  rw [correction,pin,max_eq_right (den_lb hz)]

theorem chart_le (hz : 0 ≤ z.im) : ‖chart z‖ ≤ 1 := by
  rw [chart,norm_div,div_le_one (norm_pos_iff.mpr (den hz))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.sub_im,
    Complex.add_im,Complex.I_re,Complex.I_im]
  nlinarith

theorem chart_real (x : ℝ) : ‖chart x‖ = 1 := by
  have hc : ‖(x:ℂ) - Complex.I‖ = ‖(x:ℂ) + Complex.I‖ := by
    simpa [sub_eq_add_neg] using Complex.norm_conj ((x:ℂ) + Complex.I)
  rw [chart,norm_div,hc,div_self (norm_ne_zero_iff.mpr (den (by simp)))]

theorem chart_lt (hz : 0 < z.im) : ‖chart z‖ < 1 := by
  rw [chart,norm_div,div_lt_one (norm_pos_iff.mpr (den hz.le))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.sub_im,
    Complex.add_im,Complex.I_re,Complex.I_im]
  nlinarith

theorem inverse_chart (hz : 0 ≤ z.im) : CayleyKernel.f (chart z) = z := by
  have hd := den hz
  have he : 1 - chart z ≠ 0 := by
    rw [chart,sub_ne_zero,ne_eq,eq_div_iff hd,one_mul]
    intro h
    exact Complex.I_ne_zero (by linear_combination h / 2)
  rw [CayleyKernel.f,MobiusChart.cayley,← mul_div_assoc,div_eq_iff he]
  unfold chart
  field_simp
  ring

theorem chart_sub (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    chart z - chart w = 2 * Complex.I * (z-w) / ((z+Complex.I)*(w+Complex.I)) := by
  unfold chart
  field_simp [den hz,den hw]
  ring

theorem chart_log (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (hne : z ≠ w) :
    log ‖chart z - chart w‖ = log 2 + log ‖z-w‖ -
      log ‖z+Complex.I‖ - log ‖w+Complex.I‖ := by
  have a := norm_ne_zero_iff.mpr (den hz)
  have b := norm_ne_zero_iff.mpr (den hw)
  have c := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [chart_sub hz hw,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_ofNat,norm_mul,log_div (mul_ne_zero (by norm_num) c)
    (mul_ne_zero a b),log_mul (by norm_num) c,log_mul a b]
  ring

theorem chart_harmonic (hz : 0 ≤ z.im) (y : ℝ) (hne : z ≠ (y:ℂ)) :
    HarmonicKernel.K (chart z) (chart y) =
      -2 * log ‖(y:ℂ)-z‖ + correction z + correction y := by
  have he : ‖1 - chart z * conj (chart y)‖ = ‖chart z - chart y‖ := by
    have hh : chart y * conj (chart y) = 1 := by
      simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,chart_real]
    rw [norm_sub_rev (chart z),← mul_one ‖chart y - chart z‖,← chart_real y,
      ← Complex.norm_conj (chart y),← norm_mul,sub_mul,hh]
  rw [HarmonicKernel.K,he,chart_log hz (by simp) hne,correction_eq hz,
    correction_eq (z := y) (by simp),norm_sub_rev (y:ℂ)]
  ring

theorem arch_im (x : ℝ) (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    0 ≤ (circleMap x r θ).im := by
  simp only [circleMap,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)


theorem correction_offset (hz : 0 < z.im) :
    correction z = pin z + CayleyKernel.offset (chart z) := by
  have hn := norm_ne_zero_iff.mpr (den hz.le)
  have he : 1 - chart z = 2 * Complex.I / (z+Complex.I) := by
    unfold chart
    field_simp [den hz.le]
    ring
  have h₂ : (2:ℝ) ≠ 0 := by norm_num
  rw [← CayleyKernel.log_offset (chart_lt hz),inverse_chart hz.le,
    (CayleyKernel.derivative (chart_lt hz)).deriv,correction_eq hz.le,he,
    norm_div,norm_pow,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,
    log_div h₂ (pow_ne_zero _ (div_ne_zero h₂ hn)),log_pow,log_div h₂ hn,pin]
  norm_num
  ring

theorem disk_covariance (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    kernel correction z w = -log ‖chart z - chart w‖ - log ‖1-chart z * conj (chart w)‖ := by
  have hne' : chart z ≠ chart w := by
    intro h
    apply hne
    rw [← inverse_chart hz.le,h,inverse_chart hw.le]
  have h := CayleyKernel.covariance (chart_lt hz) (chart_lt hw) hne'
  rw [inverse_chart hz.le,inverse_chart hw.le,pinned_eq,kernel] at h
  rw [kernel,correction_offset hz,correction_offset hw]
  linarith only [h]

theorem correction_lip (z w : ℂ) : correction z - correction w ≤ 2 * ‖z-w‖ := by
  simpa only [correction,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using
    pin_lip (z+Complex.I) (w+Complex.I)

theorem correction_error (x : ℝ) (hr : 0 < r) :
    |avg x r correction - correction x| ≤ 2*r := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [← avg_const x r (-(2*r) + correction x)]
    apply avg_mono (good_const _ _ _) (good_cont correction_cont _ _)
    intro t _
    have h := correction_lip x (circleMap x r t)
    rw [norm_sub_rev, radius x t hr] at h
    linarith
  · rw [← avg_const x r (2*r + correction x)]
    apply avg_mono (good_cont correction_cont _ _) (good_const _ _ _)
    intro t _
    have h := correction_lip (circleMap x r t) x
    rw [radius x t hr] at h
    linarith

theorem chart_defect (hz : 0 ≤ z.im) :
    1 - ‖chart z‖ ^ 2 = 4 * z.im / ‖z+Complex.I‖^2 := by
  rw [chart,norm_div,div_pow,sub_div' (pow_ne_zero 2 (norm_ne_zero_iff.mpr (den hz)))]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.add_re,Complex.sub_im,Complex.add_im,Complex.I_re,Complex.I_im]
  ring

theorem chart_diag (hz : 0 < z.im) :
    HarmonicKernel.K (chart z) (chart z) = 2 * correction z - 2 * log (2*z.im) := by
  rw [HarmonicKernel.diagonal (chart_lt hz),chart_defect hz.le,
    correction_eq hz.le,log_div (by positivity)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (den hz.le))),log_pow,
    log_mul (by norm_num : (4:ℝ) ≠ 0) hz.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) hz.ne',
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  ring

theorem chart_cont (hz : 0 ≤ z.im) : ContinuousAt chart z :=
  (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (den hz)

end DiskDet.Semicircle
end

