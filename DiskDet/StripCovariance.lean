import DiskDet.StripGreen
import DiskDet.SemicircleFull

/-! Exact mixed covariance at arbitrary semicircles. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open HarmonicMass HarmonicKernel
variable {r s : ℝ} {z : ℂ}
theorem trace_read_at (y : ℝ) (hs : 0 < s) :
    Represents (observe (toL2 (traceVector y hs)))
      (pullZero (zoom y hs).inv potential) := by
  have he : traceVector y hs = (zoom y hs).inv.action (traceVector 0 one_pos) := by
    apply (zoom y hs).unitary.injective
    rw [traceVector_zoom]
    exact ((zoom y hs).action_inverse _).symm
  rw [he]
  apply pull_read
  intro t
  refine (pin_read t).trans ?_
  exact setIntegral_congr_fun measurableSet_ball (fun _ hz => by rw [potential_on hz])

theorem green_test_at (y : ℝ) (hs : 0 < s) (hz : 0 < z.im) :
    pullZero (zoom y hs).inv potential (chart z) =
      avg y s (kernel correction z) - test (meanVector y s) z := by
  have hb := mem_ball_zero_iff.mpr (chart_lt hz)
  rw [pullZero,indicator_of_mem hb,Function.comp_apply,
    potential_on ((zoom y hs).inv.interior hb),arc_green_at y hs hz]
  have hg : Good y s (kernel correction z) :=
    ((good_singular y s z).add (good_const _ _ _)).add (good_cont correction_cont y s)
  have ht : test (meanVector y s) z = avg y s (test (pointL2 (chart z))) := by
    rw [test,test_avg _ _ hs,real_inner_comm]
  rw [ht,← avg_sub_good hg (good_test _ _ hs)]
  rw [avg,avg,intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  apply congrArg (Real.pi⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,arc_avoids y hs z] with θ hθ hn
  have hw := arch_pos y hs hθ
  rw [Function.comp_apply,zeroGreen,disk_covariance hz hw hn,test,
    pointL2_inner (chart_lt hz) (chart_lt hw),K]
  ring

theorem trace_mixed_at (x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ⟪traceVector x hr,traceVector y hs⟫_ℝ =
      paired correction x r y s - ⟪meanVector x r,meanVector y s⟫_ℝ := by
  have hg : Good x r (fun z => avg y s (kernel correction z)) := by
    simp_rw [first_avg correction_cont y hs]
    exact (((good_trunc x r y hs).mul (-2)).add
      (good_cont correction_cont x r)).add (good_const _ _ _)
  rw [arc_read_at x hr (pull_cont _ potential_cont potential_off)
      (fun _ hz => indicator_of_notMem hz _) (trace_read_at y hs),paired,
    real_inner_comm (meanVector y s),← test_avg _ _ hr,← avg_sub_good hg (good_test _ _ hr)]
  apply arc_congr_open
  intro θ hθ
  exact green_test_at y hs (arch_pos x hr hθ)


theorem general_cov (A : SmoothBasis) (x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ProbabilityTheory.covariance (fullMean A x r) (fullMean A y s) freeSource =
      -2 * avg x r (truncated y s) + avg x r correction + avg y s correction := by
  rw [full_covariance A x hr y hs,trace_mixed_at x y hr hs,sub_add_cancel,
    paired_eq correction_cont x r y hs]

theorem full_mixed_cov (A : SmoothBasis) (hr : 0 < r) (hs : 0 < s) :
    ProbabilityTheory.covariance (fullMean A 0 r) (fullMean A 0 s) freeSource =
      -2 * Real.log (max s r) + avg 0 r correction + avg 0 s correction := by
  rw [full_covariance A 0 hr 0 hs,trace_mixed_at 0 0 hr hs,sub_add_cancel,paired_same correction_cont 0 hr hs]

end DiskDet.DiameterGreen
