import DiskDet.DiameterGreen

/-! The residual has zero Laplacian. The diameter average on tests
is the actual unit semicircle functional of the disk model. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open Sobolev

def w (y : ℝ) := 4 / (1+y^2)
theorem cw : Continuous w :=
  continuous_const.div (continuous_const.add (continuous_id'.pow 2)) (by intro; positivity)

def trace (t : ℂ → ℝ) := (2 * Real.pi)⁻¹ * ∫ y : ℝ in -1..1, w y * t (plane (0,y))

theorem trace_eq {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    trace f = avg 0 1 (f ∘ chart) := by
  rw [trace, diameter_average hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [plane_zero,w]
  field_simp
  norm_num

theorem trace_test (t : Test) :
    ⟪traceVector 0 one_pos, into t⟫_ℝ = trace t.val := by
  rw [trace_inner,trace_apply,trace_eq (smooth t).continuous.continuousOn]
  rfl

theorem error_weak :
    WeakHarmonic (unitCorrection + unitShift • oneImage - cayleyDrift) := by
  apply (weakHarmonic_iff _).mpr
  intro t
  rw [map_sub,cayley_coefficient,sub_self]

theorem bulk_weak (t : Test) :
    (∫ z in D, pinD z * (-(Δ t.val) z)) =
      ∫ z in D, toL2 (traceVector 0 one_pos) z * (-(Δ t.val) z) := by
  have he := error_weak t
  rw [cayley_drift_error] at he
  have hc := weakHarmonic_one t
  rw [hc,mul_zero,add_zero] at he
  have hh := (sub_eq_zero.mp he).symm
  simp_rw [← negativeLap_eq]
  rw [hh]
  change ⟪into (negativeLap t), observe (toL2 (traceVector 0 one_pos))⟫_ℝ = _
  rw [real_inner_comm,Sobolev.pairing,L2.inner_def,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [values_ae (negativeLap t)] with z hz
  rw [hz,RCLike.inner_apply']
  by_cases h : z ∈ D
  · simp [h]
  · simp [h,image_eq_zero_of_notMem_tsupport (fun he => h (inside (negativeLap t) he))]

end DiskDet.DiameterGreen
