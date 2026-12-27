import DiskDet.StripPeakReflect
import DiskDet.StripCenteredLaw

/-! Time reversal of the full trajectory seen from its maximum, including the exponential bias. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}


theorem centered_integral (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ g, F g ∂centeredMeasure A ha) = ∫⁻ ω, biased a F (path A ω) ∂freeSource := by
  rw [centeredMeasure,lintegral_map hf (centered_meas A ha),
    lintegral_withDensity_eq_lintegral_mul _ (peakWeight_meas A ha) (show Measurable (fun ω => F (centeredPath A ha ω)) from hf.comp (centered_meas A ha))]
  apply lintegral_congr_ae
  filter_upwards [peakTime_spec A ha] with ω h
  change peakWeight A ha ω * F (centeredPath A ha ω) = biased a F (path A ω)
  rw [biased_at F h,peakWeight]
  by_cases ht : peakTime A ha ω ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    rfl
  rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_mul]

theorem centered_reversal (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ g, F g ∂centeredMeasure A ha) = ∫⁻ g, F (reverse g) ∂centeredMeasure A ha := by
  have hm := biased_meas a hf
  rw [centered_integral A ha hf,← lintegral_map hm (path_meas A),
    ← reflected_law A (drift a),lintegral_map hm (reflected_meas A _),
    lintegral_withDensity_eq_lintegral_mul _ (weightAtOne_meas A _) (show Measurable (fun ω => biased a F (reflected A (drift a) ω)) from hm.comp (reflected_meas A _)),
    centeredMeasure,lintegral_map (show Measurable (fun g => F (reverse g)) from hf.comp reverse_meas)
      (centered_meas A ha),lintegral_withDensity_eq_lintegral_mul _ (peakWeight_meas A ha)
      (show Measurable (fun ω => F (reverse (centeredPath A ha ω))) from (hf.comp reverse_meas).comp (centered_meas A ha))]
  exact lintegral_congr_ae (reflected_bias A ha F)

theorem centered_symmetric (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure.map reverse = (centeredLaw A ha).toMeasure := by
  have h : (centeredMeasure A ha).map reverse = centeredMeasure A ha := by
    ext E hE
    have he := centered_reversal A ha ((measurable_const (a := (1:ℝ≥0∞))).indicator hE)
    rw [lintegral_indicator_const hE,one_mul] at he
    rw [he,← lintegral_map ((measurable_const (a := (1:ℝ≥0∞))).indicator hE) reverse_meas,
      lintegral_indicator_const hE,one_mul]
  change ((peakMass A ha)⁻¹ • centeredMeasure A ha).map reverse =
    (peakMass A ha)⁻¹ • centeredMeasure A ha
  rw [Measure.map_smul,h]

end DiskDet.DiameterGreen.Grid
