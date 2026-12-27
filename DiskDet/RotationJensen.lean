import DiskDet.QuarterTurn
import DiskDet.GaussianDual

/-! # Jensen's inequality along the Gaussian rotation -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

variable {n : ℕ}

def len := Real.pi / 2

theorem len_pos : 0 < len := half_pos Real.pi_pos

theorem slope_bound {f : Vec n → ℝ} (hf : LipschitzWith 1 f)
    (w : Vec n × Vec n) (t : ℝ) : |slope f w t| ≤ ‖w.1‖ + ‖w.2‖ := by
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ f (point w t)).le_of_opNorm_le _ _).trans
    (b := 1 * ‖velocity w t‖)
  · rw [one_mul,← (point_deriv w t).deriv]
    simpa using norm_deriv_le_of_lipschitz (x₀ := t) (path_lipschitz w)
  · simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := point w t) hf

theorem path_Jensen (b : ℝ) {f : Vec n → ℝ} (hf : LipschitzWith 1 f) :
    ∀ᵐ w ∂(std n).prod (std n), ENNReal.ofReal len * ex (b * (f w.2 - f w.1)) ≤
      ∫⁻ t in Ioc 0 len, ex (b * len * slope f w t) := by
  filter_upwards [slope_eq hf] with w hw
  let g := fun t => b * len * slope f w t
  have hm : Measurable g := measurable_const.mul (slope_meas f).of_uncurry_left
  have hb (t : ℝ) : ‖g t‖ ≤ |b*len| * (‖w.1‖ + ‖w.2‖) := by
    unfold g
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (slope_bound hf w t) (abs_nonneg _)
  have hi : IntegrableOn g (Ioc 0 len) := Integrable.of_bound hm.aestronglyMeasurable _
    (ae_of_all _ hb)
  have he : IntegrableOn (Real.exp ∘ g) (Ioc 0 len) := by
    apply Integrable.of_bound hm.exp.aestronglyMeasurable
      (Real.exp (|b*len| * (‖w.1‖ + ‖w.2‖)))
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb t))
  have hid : (∫ t in Ioc 0 len, g t) = b * len * (f w.2 - f w.1) := by
    have hd := (integral_derivative (hf.comp (path_lipschitz w)) 0 len).2
    rw [intervalIntegral.integral_of_le len_pos.le] at hd
    have hs : (∫ t in Ioc 0 len, slope f w t) = f w.2 - f w.1 := by
      rw [integral_congr_ae (ae_restrict_of_ae hw),hd]
      simp [point,len]
    exact (integral_const_mul _ _).trans (congrArg (b * len * ·) hs)
  have h := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr len_pos).ne')
    (by rw [Real.volume_Ioc]; finiteness) (ae_of_all _ fun _ => Set.mem_univ _) hi he
  rw [setAverage_eq,setAverage_eq,Real.volume_real_Ioc_of_le len_pos.le,sub_zero,
    smul_eq_mul,smul_eq_mul,hid,show len⁻¹ * (b * len * (f w.2 - f w.1)) =
      b * (f w.2 - f w.1) by have := len_pos.ne'; field_simp] at h
  have h' := (le_inv_mul_iff₀ len_pos).mp h
  unfold ex
  rw [← ENNReal.ofReal_mul len_pos.le]
  exact (ENNReal.ofReal_le_ofReal h').trans_eq (ofReal_integral_eq_lintegral_ofReal he
    (ae_of_all _ fun _ => (Real.exp_pos _).le))

end DiskDet.GaussianDistance

