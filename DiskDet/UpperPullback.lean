import DiskDet.UpperTests
import DiskDet.DiameterLaw

/-! Fields in the upper half-plane are evaluated on smooth compactly
supported densities. Both the random field and the deterministic log terms
are pulled back on tests. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000




def onUpper (u : H0) (t : TestH) := readTest (lowerTest t) u

theorem upper_integral (g : ℂ → ℝ) (t : TestH) :
    (∫ z in D, g z * (lowerTest t).val z) = ∫ w in H, g (chart w) * t.val w := by
  rw [change_area]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [lower_eval _ hz,left hz]
  ring

theorem onUpper_represents {u : H0} {g : ℂ → ℝ} (hu : Represents u g) (t : TestH) :
    onUpper u t = ∫ w in H, g (chart w) * t.val w :=
  (hu _).trans (upper_integral _ _)

def pinField (B : SmoothBasis) (smp : FreeSample) :=
  diskSample B smp + (-fullMean B 0 1 smp) • oneImage

def gff (B : SmoothBasis) (smp : FreeSample) := onUpper (pinField B smp)

def logMax (w : ℂ) := Real.log (max 1 ‖w‖)
def jacLog (z : ℂ) := Real.log ‖deriv f z‖

theorem logMax_cont : Continuous logMax :=
  (continuous_const.max continuous_norm).log (fun _ =>
    ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))

theorem jacLog_cont : ContinuousOn jacLog D := by
  have hc : ContinuousOn (fun z => CayleyKernel.offset z + 2 * logMax (f z)) D :=
    offset_continuous.continuousOn.add (continuousOn_const.mul (logMax_cont.comp_continuousOn cont_f))
  refine hc.congr fun z hz => ?_
  exact (sub_eq_iff_eq_add.mp (CayleyKernel.log_offset (mem_ball_zero_iff.mp hz)))

theorem drift_test (t : Test) :
    readTest t cayleyDrift = (∫ z in D, jacLog z * t.val z) -
      2 * (∫ w in H, logMax w * (liftTest t).val w) := by
  have hi : IntegrableOn (fun z => logMax (f z) * t.val z) D :=
    Chart.test_integrable (logMax_cont.comp_continuousOn cont_f) t
  rw [cayleyDrift,read_plane,test_integral,← integral_const_mul,
    ← integral_sub (Chart.test_integrable jacLog_cont t) (hi.const_mul 2)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only [jacLog,logMax]
  rw [← CayleyKernel.log_offset (mem_ball_zero_iff.mp hz)]
  unfold f
  ring

/-- Evaluation of φ_H − 2q log max(1,|w|) + c on an upper-half-plane test. -/
def phi (q : ℝ) (h : TestH → ℝ) (c : ℝ) (t : TestH) :=
  h t - 2*q*(∫ w in H, logMax w * t.val w) + c*(∫ w in H, t.val w)

def pull (q : ℝ) (h : TestH → ℝ) (t : Test) :=
  h (liftTest t) / q + ∫ z in D, jacLog z * t.val z

theorem mass_test (t : Test) :
    (∫ w in H, (liftTest t).val w) = readTest t oneImage := by
  rw [oneImage,read_plane]
  simpa using test_integral (fun _ => 1) t

theorem pull_eval (B : SmoothBasis) {q : ℝ} (hq : 0 < q) (smp : FreeSample) (c : ℝ) (t : Test) :
    pull q (phi q (gff B smp) c) t =
      readTest t (q⁻¹ • (pinField B smp + c • oneImage) + cayleyDrift) := by
  rw [pull,phi,gff,onUpper,lower_lift,mass_test,map_add,map_smul,map_add,map_smul,
    smul_eq_mul,smul_eq_mul,drift_test]
  field_simp
  ring

end DiskDet.Upper
