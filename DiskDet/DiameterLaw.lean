import DiskDet.DiameterUnique
import DiskDet.DiameterTrace

/-! Exact normalization for the field pinned by the image of the unit semicircle.
Both the Green potential and its self-energy are identified before applying the
Gaussian change of measure. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


open Semicircle

theorem pin_read (t : Test) :
    readTest t (Chart.embedding (traceVector 0 one_pos)) = ∫ z in D, pinD z * t.val z := by
  change ⟪into t,observe U⟫_ℝ = _
  rw [real_inner_comm,Sobolev.pairing,L2.inner_def,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [potential_ae,values_ae t] with z hz ht
  rw [hz,ht,RCLike.inner_apply']
  by_cases h : z ∈ D
  · simp [h,potential_on h]
  · simp [h,potential_off _ h]

theorem pin_norm : ‖traceVector 0 one_pos‖^2 = avg 0 1 (pinD ∘ chart) := by
  rw [← real_inner_self_eq_norm_sq, trace_continuous_rep potential_cont potential_ae]
  apply arc_congr_open
  intro θ hθ
  exact potential_on (mem_ball_zero_iff.mpr (chart_lt (arch_pos 0 one_pos hθ)))

theorem pin_shift : unitShift = -pinEnergy / 2 := by
  linarith only [pinD_difference,pin_norm]

theorem pin_variance : fullVariance 0 one_pos = -2 * Real.circleAverage CayleyKernel.offset 0 1 := by
  rw [offset_boundary_mean,fullVariance,pin_norm,pinD_energy]
  ring

theorem drift_eq : unitCorrection + unitShift • oneImage = cayleyDrift := by
  apply Chart.eq_by_tests
  intro t
  apply sub_eq_zero.mp
  rw [← map_sub,cayley_drift_error,pin_read,pin_norm]
  ring

/-- Change of variables for the pinned pullback, including the infinite-measure
Jacobian and the actual logarithmic correction. -/
theorem cayley_law (B : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    (freeSource.prod (FullField.constantMeasure q)).map (fun z : FreeSample × ℝ =>
      q⁻¹ • (diskSample B z.1 + (-fullMean B 0 1 z.1) • oneImage + z.2 • oneImage) +
        cayleyDrift) =
      ENNReal.ofReal q • diskLaw B q q := by
  rw [← drift_eq]
  exact unit_pin_change B hq

end DiskDet.DiameterGreen
