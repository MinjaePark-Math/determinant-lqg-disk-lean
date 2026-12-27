import DiskDet.RotationJensen

/-! # A dimension-free Gaussian exponential estimate via rotation -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

variable {n : ℕ}

theorem slope_exp (b t : ℝ) {f : Vec n → ℝ} (hf : LipschitzWith 1 f) :
    (∫⁻ w, ex (b * slope f w t) ∂(std n).prod (std n)) ≤ ex (b^2 / 2) := by
  have hc : Continuous (fun p : (Vec n →L[ℝ] ℝ) × Vec n => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h : Measurable (fun w : Vec n × Vec n => ex (b * fderiv ℝ f w.1 w.2)) :=
    ex_meas.comp (measurable_const.mul (hc.measurable.comp
      (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)))
  apply le_trans ((rotate n t).lintegral_comp h).le
  rw [lintegral_prod _ h.aemeasurable]
  apply (lintegral_mono fun x => derivative_exp b hf x).trans
  simp

/-- The exponential moment of a Lipschitz increment is bounded uniformly in the block size. -/
theorem increment_exp (b : ℝ) {f : Vec n → ℝ} (hf : LipschitzWith 1 f) :
    (∫⁻ w, ex (b * (f w.2 - f w.1)) ∂(std n).prod (std n)) ≤ ex ((b*len)^2 / 2) := by
  have hm : Measurable (fun w : Vec n × Vec n => ex (b * (f w.2 - f w.1))) :=
    ex_meas.comp (measurable_const.mul ((hf.continuous.measurable.comp measurable_snd).sub
      (hf.continuous.measurable.comp measurable_fst)))
  have hs : Measurable (Function.uncurry (fun w : Vec n × Vec n =>
      fun t => ex (b * len * slope f w t))) :=
    ex_meas.comp (measurable_const.mul (slope_meas f))
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr len_pos).ne' ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul _ hm]
  apply (lintegral_mono_ae (path_Jensen b hf)).trans
  rw [lintegral_lintegral_swap hs.aemeasurable]
  apply (lintegral_mono fun t => slope_exp (b*len) t hf).trans
  simp only [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm,le_refl]

end DiskDet.GaussianDistance

