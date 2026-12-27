import DiskDet.StripPoleLength

/-! Transport the original Gaussian coordinates and constant jointly. -/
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
open Semicircle Real DiameterGreen.Grid DiameterGreen
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

def infinite (a : ℝ) := freeSource.prod (FullField.constantMeasure (boundaryCharge a - a))

theorem first_ae (a : ℝ) {p : Ω → Prop} (hp : ∀ᵐ ω ∂freeSource, p ω) :
    ∀ᵐ z ∂infinite a, p z.1 :=
  Measure.quasiMeasurePreserving_fst.ae hp

theorem changePin_meas (a : ℝ) : Measurable (changePin A a) :=
  ((DiameterGreen.adjust_meas A (drift a)).comp measurable_fst).prodMk
    ((measurable_snd.sub ((full_meas A 0 1).comp measurable_fst)).add measurable_const)

theorem change_field (a : ℝ) : ∀ᵐ z ∂infinite a,
    freeStrip A a z = twoPoles A a (changePin A a z) := by
  filter_upwards [first_ae a (adjust_ae A (drift a))] with z h
  simp only [freeStrip,twoPoles,changePin,Upper.pinField,h,DiameterGreen.translated,newConstant,shift_identity,
    ← DiameterGreen.drift_eq,map_add,map_smul,smul_add,add_smul,sub_smul,mul_smul,neg_smul,
    map_neg,map_sub]
  abel

def decodePoles (a : ℝ) (h : LocalDual) : Ω × ℝ :=
  coordinates A (globalize (h - a • J))

theorem decodePoles_meas (a : ℝ) : Measurable (decodePoles A a) :=
  (measurable_coordinates A).comp
    (globalize_meas.comp (measurable_id.sub measurable_const))

theorem decode_two (a : ℝ) : (decodePoles A a ∘ twoPoles A a) =ᵐ[infinite a] id := by
  filter_upwards [first_ae a (Palm.MarkLimit.Block.whole_coordinates A)] with z h
  rw [Function.comp_apply,decodePoles,twoPoles,add_sub_cancel_right,globalize_code]
  exact h z.2

theorem decode_free (a : ℝ) :
    (decodePoles A a ∘ freeStrip A a) =ᵐ[infinite a] changePin A a := by
  filter_upwards [change_field A a,first_ae a (adjust_push A (drift a)
    (Palm.MarkLimit.Block.whole_coordinates A))] with z hz h
  rw [Function.comp_apply,hz,decodePoles,twoPoles,add_sub_cancel_right,globalize_code]
  exact h (changePin A a z).2

theorem changePin_law (ha : a ∈ Ioo (0:ℝ) 2) :
    MeasurePreserving (changePin A a) (infinite a) (infinite a) := by
  refine ⟨changePin_meas A a,?_⟩
  have he : (infinite a).map (freeStrip A a) = (infinite a).map (twoPoles A a) :=
    two_pole_law A ha
  rw [← Measure.map_congr (decode_free A a),
    ← Measure.map_map (decodePoles_meas A a) (freeStrip_meas A a),he,
    Measure.map_map (decodePoles_meas A a) (twoPoles_meas A a),
    Measure.map_congr (decode_two A a),Measure.map_id]

end Fixed
end Radius
end DiskDet.TripleAction.Strip
