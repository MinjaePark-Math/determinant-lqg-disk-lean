import DiskDet.StripApprox

/-! Evaluate finite-radius lateral lengths on the line, retaining the chart error. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

def lineDensity (a r : ℝ) (k : ℕ) (ω : Ω) (x : ℝ) :=
  (criticalScale a : ℝ≥0∞) * (ENNReal.ofReal (lengthDensity A a r (x,ω)) *
    (tilt k (fullMean A 0 1 ω) (path A ω) a (atLine x) : ℝ≥0∞))

theorem line_all (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∀ᵐ ω ∂freeSource, ∀ E : Set B, MeasurableSet E → (approx A a r k ω).toMeasure E =
      ∫⁻ x in region k E, lineDensity A a r k ω x := by
  filter_upwards [arcLength_ae A ha hr] with ω hw
  intro E he
  let F := fun u => (tilt k (fullMean A 0 1 ω) (path A ω) a u : ℝ≥0∞)
  have hm : Measurable F :=
    (tilt k (fullMean A 0 1 ω) (path A ω) a).continuous.measurable.coe_nnreal_ennreal
  have hl : Measurable (fun x => ENNReal.ofReal (lengthDensity A a r (x,ω))) :=
    (lengthDensity_meas A hr a).ennreal_ofReal.comp measurable_prodMk_right
  change ((band k (criticalScale a • arcLength A a r ω)).toMeasure.withDensity F) E = _
  rw [withDensity_apply _ he,band,FiniteMeasure.restrict_measure_eq,Measure.restrict_restrict he,
    inter_comm E,FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_smul,hw,
    Measure.map_smul,Measure.map_map rim.symm.continuous.measurable Semicircle.edge_cont.measurable,
    Measure.restrict_smul,lintegral_smul_measure]
  change (criticalScale a : ℝ≥0∞) *
    (∫⁻ u in {u | side k u} ∩ E, F u ∂(halfLength A a r ω).map atLine) = _
  rw [setLIntegral_map ((side_meas k).inter he) hm atLine_cont.measurable]
  change (criticalScale a : ℝ≥0∞) *
    (∫⁻ x in region k E, F (atLine x) ∂halfLength A a r ω) = _
  rw [halfLength,← lintegral_indicator (region_meas k he),
    lintegral_withDensity_eq_lintegral_mul _ hl ((show Measurable (fun x => F (atLine x)) from hm.comp atLine_cont.measurable).indicator
      (region_meas k he)),← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← lintegral_indicator (region_meas k he)]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ region k E <;> simp [h,lineDensity,F]

theorem line_eval (ha : 0 < a) (hr : 0 < r) (k : ℕ) {E : Set B} (he : MeasurableSet E) :
    ∀ᵐ ω ∂freeSource, (approx A a r k ω).toMeasure E =
      ∫⁻ x in region k E, lineDensity A a r k ω x := by
  exact (line_all A ha hr k).mono fun _ h => h E he

theorem window_eval (a r : ℝ) (k : ℕ) {E : Set B} (he : MeasurableSet E) (ω : Ω) :
    windowMass A a r (region k E) ω =
      ∫⁻ x in region k E, profile a r x (fieldDiff A r (ω,x)) := by
  rw [← lintegral_indicator (region_meas k he)]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ region k E <;> simp [raw,h]

end Fixed
end Radius
end DiskDet.TripleAction.Strip
