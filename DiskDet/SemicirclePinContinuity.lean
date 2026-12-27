import DiskDet.SemicirclePinDefect

/-! # Continuity of the harmonic arc potential up to the boundary
A single integrable bound suffices even at the two ends of the pinning arc. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open HarmonicKernel Real Metric
open scoped ComplexConjugate

theorem K_closed_estimate {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    ‖K z w‖ ≤ 2 * log 2 + K w w := by
  have hd : 0 < 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have hm : ‖z * conj w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  have hl := norm_sub_norm_le (1:ℂ) (z*conj w)
  have hu := norm_sub_le (1:ℂ) (z*conj w)
  rw [norm_one] at hl hu
  have hpos : 0 < ‖1-z*conj w‖ := by linarith
  have hi := log_le_log hd (show 1-‖w‖^2 ≤ 2 * ‖1-z*conj w‖ by nlinarith [sq_nonneg (1-‖w‖)])
  rw [log_mul (by norm_num) hpos.ne'] at hi
  have hj := log_le_log hpos (show ‖1-z*conj w‖ ≤ 2 by linarith)
  have hk := log_nonpos hd.le (show 1-‖w‖^2 ≤ 1 by linarith [sq_nonneg ‖w‖])
  rw [diagonal hw,K,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem pinK_closed (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (pinK x r) (closedBall 0 1) := by
  let g := fun θ => 2 * log 2 + (2 * correction (circleMap x r θ) -
      2 * (log (2*r) + log (sin θ)))
  have hg : IntegrableOn g (Ioo 0 π) := by
    have hc := (good_cont correction_cont x r).1
    have hl := (intervalIntegrable_log_sin (a := 0) (b := π)).1
    have h : IntegrableOn g (Ioc 0 π) :=
      (integrable_const _).add ((hc.integrable.const_mul _).sub
        (((integrable_const _).add hl.integrable).const_mul _))
    exact h.mono_set Ioo_subset_Ioc_self
  intro z hz
  unfold ContinuousWithinAt pinK avg
  simp only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  apply tendsto_const_nhds.mul
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[closedBall (0:ℂ) 1] z)
    (F := fun y θ => K y (chart (circleMap x r θ))) (f := fun θ => K z (chart (circleMap x r θ)))
    g ?_ ?_ hg.integrable ?_
  · refine Eventually.of_forall fun _ => Measurable.aestronglyMeasurable ?_
    unfold K chart
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hw := chart_lt (arch_pos x hr hθ)
    have he := K_closed_estimate (mem_closedBall_zero_iff.mp hy) hw
    rw [← pointL2_inner hw hw,real_inner_self_eq_norm_sq] at he
    unfold g
    rw [← arcVector_sq x hr hθ]
    exact he
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    let w := chart (circleMap x r θ)
    have hw : ‖w‖ < 1 := chart_lt (arch_pos x hr hθ)
    have hn : 1-z*conj w ≠ 0 := by
      have ht : ‖z * conj w‖ < 1 := by
        rw [norm_mul,Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg w) (mem_closedBall_zero_iff.mp hz)).trans_lt hw
      exact sub_ne_zero.mpr fun he => by rw [← he,norm_one] at ht; exact lt_irrefl _ ht
    have hc : ContinuousAt (fun y : ℂ => ‖1-y*conj w‖) z := by fun_prop
    have h : ContinuousAt (fun y => K y w) z :=
      continuousAt_const.mul (hc.log (norm_ne_zero_iff.mpr hn))
    exact h.continuousWithinAt


end DiskDet.Semicircle
end
