import DiskDet.SemicirclePinDirichlet
import DiskDet.ChartTilt

/-! # The remaining error in the explicit half-plane drift
After evaluating the harmonic contribution, both residuals are Dirichlet
Green identities. This is a formula for the error on each compact test. -/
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

open Metric

theorem offset_continuous : Continuous CayleyKernel.offset := by
  have hn (z : ℂ) : max ‖1-z‖ ‖1+z‖ ≠ 0 := by
    by_cases he : z = 1
    · subst z
      exact ne_of_gt (lt_of_lt_of_le (norm_pos_iff.mpr (by norm_num : (1:ℂ)+1 ≠ 0))
        (le_max_right _ _))
    exact ne_of_gt (lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he)))
      (le_max_left _ _))
  exact continuous_const.sub (continuous_const.mul
    (((continuous_const.sub continuous_id).norm.max (continuous_const.add continuous_id).norm).log hn))

theorem pinK_continuous (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (pinK x r) D := by
  have h : ContinuousOn (fun z => ⟪pointL2 z,meanVector x r⟫_ℝ) D :=
    ContinuousOn.inner (𝕜 := ℝ)
      (fun _ hz => (point_cont (mem_ball_zero_iff.mp hz)).continuousWithinAt) continuousOn_const
  exact h.congr fun _ hz => pinK_inner x hr (mem_ball_zero_iff.mp hz)

theorem pinD_continuous : ContinuousOn pinD D :=
  ((offset_continuous.continuousOn.add continuousOn_const).sub
    (pinK_continuous 0 one_pos)).congr fun _ hz => pinD_eq (mem_ball_zero_iff.mp hz)

def cayleyDrift := observe (plane CayleyKernel.offset offset_continuous)

theorem pinD_test (t : Test) :
    (∫ z in D, pinD z * t.val z) =
      readTest t cayleyDrift + avg 0 1 correction * readTest t oneImage -
        readTest t (pinHarmonic 0 1) := by
  have ho := Chart.test_integrable offset_continuous.continuousOn t
  have hc := Chart.test_integrable (continuousOn_const (c := avg 0 1 correction)) t
  have hk := Chart.test_integrable (pinK_continuous 0 one_pos) t
  rw [cayleyDrift,read_plane,oneImage,read_plane,pinK_represents 0 one_pos t]
  simp only [one_mul]
  have hs : IntegrableOn (fun z => CayleyKernel.offset z * t.val z +
      avg 0 1 correction * t.val z) D := ho.add hc
  rw [← integral_const_mul,← integral_add ho hc,← integral_sub hs hk]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [pinD_eq (mem_ball_zero_iff.mp hz)]
  ring

theorem cayley_drift_error (t : Test) :
    readTest t (unitCorrection + unitShift • oneImage - cayleyDrift) =
      (readTest t (Chart.embedding (traceVector 0 one_pos)) -
        ∫ z in D, pinD z * t.val z) +
      (avg 0 1 (pinD ∘ chart) - ‖traceVector 0 one_pos‖^2) / 2 * readTest t oneImage := by
  have he := pinD_difference
  rw [pinEnergy_eq] at he
  rw [pinD_test,unitCorrection,map_sub,map_add,map_add,map_smul,smul_eq_mul]
  linear_combination (readTest t oneImage / 2) * he


end DiskDet.Semicircle
end
