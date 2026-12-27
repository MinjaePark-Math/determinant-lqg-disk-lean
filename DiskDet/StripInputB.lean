import DiskDet.StripMovingGlobal
import DiskDet.StripMovingSplit

/-! Input B. The full tilted Gaussian formula for the original three-point disk in the manuscript convention. -/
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

def liouville (a : ℝ) (z : Pair) : Uncut :=
  (boundaryCharge a • z.1,(finite z.2).toMeasure)

theorem liouville_meas (a : ℝ) : Measurable (liouville a) :=
  (measurable_const.smul measurable_fst).prodMk
    (PerimeterDraw.measurable_length (show Continuous (fun z : Pair => finite z.2) from continuous_snd))

def observePair (z : Cht) : Uncut := (z.1,z.2.toMeasure)

theorem undo_unit (ha' : 0 < a) (ν : ProbabilityMeasure Cht) :
    (atLength a 1 ν).toMeasure.map (liouville a) = ν.toMeasure.map observePair := by
  rw [atLength_eval,Measure.map_map (liouville_meas a) (put_meas a 1)]
  congr 1
  funext z
  apply Prod.ext
  · simp only [Function.comp_apply,liouville,putLength,coefficients,Real.log_one,mul_zero,
      zero_smul,add_zero,smul_smul,one_div,mul_inv_cancel₀ (charge_positive ha').ne',
      one_smul,observePair]
  · change ((1:ℝ).toNNReal • z.2.toFiniteMeasure).toMeasure = _
    rw [Real.toNNReal_one,one_smul]
    rfl

theorem tilted_chart {L : ℝ} (hl : 0 < L) :
    (atLength a L (representative target (weyl_meas target) a (ordinary A ha))).toMeasure =
      (tiltedSource ha).map (Palm.localPair ∘ produce ha A L.toNNReal (boundaryCharge a)) := by
  have ho : a ∈ Ioc (0:ℝ) 2 := ⟨ha.1,ha.2.le⟩
  have he := ordinary_at_length A ho hl
  have hp := produce_preserving ha A L.toNNReal (boundaryCharge a)
  rw [threePoint,originalFamily,dif_pos ha.2,adjusted_subcritical A ho ha.2,
    ← hp.map_eq,Measure.map_map Palm.localPair_meas hp.measurable] at he
  exact he

def insertionPair (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) : Uncut :=
  (localCode (freeBulk A ω + freeHarmonic ω + a • DiskInsertions.logField -
    (2/a * log (Semicircle.perimeter ha ω).toReal) • oneImage),
    (Sobolev.Chart.Barrier.unit (Semicircle.marked ha ω)).map Sobolev.Chart.Barrier.Shift.rim)

theorem input_B :
    (∀ᵐ ω ∂freeSource, 0 < Semicircle.perimeter ha ω ∧ Semicircle.perimeter ha ω < ∞) ∧
    Integrable (powerMass ha) freeSource ∧
    0 < (∫ ω, powerMass ha ω ∂freeSource) ∧
    IsProbabilityMeasure (tiltedSource ha) ∧
    (representative target (weyl_meas target) a (ordinary A ha)).toMeasure.map observePair =
      (tiltedSource ha).map (insertionPair A ha) := by
  refine ⟨perimeter_bounds ha,powerMass_integrable ha,powerMass_mean ha,tiltedSource_probability ha,?_⟩
  rw [← undo_unit ha.1,tilted_chart A ha one_pos,Real.toNNReal_one,
    Measure.map_map (liouville_meas a) (Palm.localPair_meas.comp
      (produce_preserving ha A 1 (boundaryCharge a)).measurable)]
  apply Measure.map_congr
  filter_upwards [produce_exact ha A 1 (boundaryCharge a)] with ω hw
  apply Prod.ext
  · have hq := (charge_positive ha.1).ne'
    simp only [Function.comp_apply,liouville,Palm.localPair,hw.1,NNReal.coe_one,log_one,
      zero_sub,mul_neg,neg_smul,map_add,map_smul,map_neg,smul_add,smul_smul,one_div,
      mul_inv_cancel₀ hq,mul_inv_cancel_left₀ hq,one_smul,insertionPair,map_sub]
    abel
  · simpa only [ENNReal.coe_one,one_smul] using hw.2

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
