import DiskDet.StripMovingPlaced

/-! Identification of the entire field in the transported unit disk. -/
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

theorem shift_insertion {p : V × ℝ} (hp : Good ha p.1) :
    Palm.insertion a p.1 (p.2 + a * log 2) - level a (size ha p) • localCode oneImage =
      (calibrated ha p.1).1 := by
  simp only [calibrated,centerShift,radiant,Palm.unitChart,Palm.insertion]
  rw [add_sub_right_comm,add_sub_assoc,← sub_smul (p.2+a*log 2) (level a (size ha p)) (localCode oneImage),
    size_shift ha hp,sub_smul (Palm.shift a (markedMass ha.1 ha.2 p.1) 1) (2/a*log (calibration a)) (localCode oneImage)]
  abel

theorem change_field (h : 0 < a) (g : Triple) (z : Cht) :
    (change a target (backChart g) z).1 = afterMap a g z.1 := by
  have hq := (charge_positive h).ne'
  simp only [change,applyChart,params,weyl,backChart,map_smul,smul_add,smul_smul,one_div,
    mul_inv_cancel₀ hq,one_smul,afterMap]

theorem placed_field (g : Triple) {p : V × ℝ} (hp : Good ha p.1)
    (hv : stripOut a (Palm.view a g p) ∈ admissibleReads) (u : H0) :
    normalized a (seen a ((onDensity (backChart g) target).adjoint u) (mappedRecord ha g p)) =
      change a target (backChart g) (ExtraField.add 1 (calibrated ha p.1,u)) := by
  apply Prod.ext
  · rw [placed_shift ha g hp,change_field ha.1,← pull_code]
    have he := pair_field (a := a) g hp.1 p.2 hv
    change localPair a (Palm.view a g p) = _ at he
    rw [he,ExtraField.add,one_smul,← shift_insertion ha hp]
    simp only [afterMap,map_add,map_sub,map_smul,pull_one,backChart]
    abel
  · exact placed_unit ha g hp ((onDensity (backChart g) target).adjoint u)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
