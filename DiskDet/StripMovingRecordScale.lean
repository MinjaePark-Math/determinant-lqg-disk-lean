import DiskDet.StripInputB

/-! Changing the normalization of the marked embedding, including the constant in the perimeter law. -/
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

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

local notation "Cht" => NearCritical.Chart
open Rechart

open Palm.MarkLimit.Block

open Sobolev.Change
variable (h : a ∈ Ioc (0:ℝ) 2)

def scaleConstant (a C : ℝ) (k : ℝ≥0) := C * (k:ℝ) ^ (2 * boundaryCharge a / a)

theorem scaleConstant_pos (a : ℝ) {C : ℝ} (hc : 0 < C) {k : ℝ≥0} (hk : 0 < k) :
    0 < scaleConstant a C k :=
  mul_pos hc (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hk) _)

theorem record_scale (t : Triple) (ha' : 0 < a) {C : ℝ} (hc : 0 < C)
    {k : ℝ≥0} (hk : 0 < k) (ν : ProbabilityMeasure Cht) :
    (TripleAction.records t C (2+4/a^2) ν).map
      (Prod.map (CriticalLocalization.up k) (centerShift a k)) =
    TripleAction.records t (scaleConstant a C k) (2+4/a^2) (centered a k ν) := by
  haveI : SFinite (perimeterLaw C (2+4/a^2)) := by unfold perimeterLaw; infer_instance
  rw [TripleAction.records,← Measure.map_prod_map _ _ (up_meas k)
    (centerShift_cont a k).measurable,scaled_base _ hc.le hk ha',
    TripleAction.records,base_density _ (scaleConstant_pos a hc hk).le,
    centered,ProbabilityMeasure.toMeasure_map]
  rfl

theorem chart_scaled (t : Triple) (a : ℝ) {k : ℝ≥0} (hk : 0 < k)
    (z : TripleAction.Record) (hz : 0 < z.1.1) :
    CriticalLocalization.stretch k (chartRecord t a z) =
      chartRecord t a (Prod.map (CriticalLocalization.up k) (centerShift a k) z) := by
  have he := length_change a (mul_pos (NNReal.coe_pos.mpr hk) hz) hk z.2
  rw [mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr hk).ne'] at he
  simp only [CriticalLocalization.stretch,chartRecord,baseRecord,CriticalLocalization.up,Prod.map,
    id_eq,← he,viewPair,fieldView,increase,push_dilate]

theorem moved_records (t : Triple) (ha' : 0 < a) {C : ℝ} (hc : 0 < C)
    {k : ℝ≥0} (hk : 0 < k) (ν : ProbabilityMeasure Cht) :
    ((TripleAction.records t C (2+4/a^2) ν).map (chartRecord t a)).map
      (CriticalLocalization.stretch k) =
    (TripleAction.records t (scaleConstant a C k) (2+4/a^2) (centered a k ν)).map
      (chartRecord t a) := by
  rw [← record_scale t ha' hc hk,Measure.map_map (CriticalLocalization.continuous_stretch k).measurable
    (TripleAction.record_meas t a),Measure.map_map (TripleAction.record_meas t a)
      ((up_meas k).prodMap (centerShift_cont a k).measurable)]
  apply Measure.map_congr
  have hp : ∀ᵐ L ∂perimeterLaw C (2+4/a^2), 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hv : ∀ᵐ z ∂TripleAction.records t C (2+4/a^2) ν, 0 < z.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hp)
  exact hv.mono fun z hz => chart_scaled t a hk z hz

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
