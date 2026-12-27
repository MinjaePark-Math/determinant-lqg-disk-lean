import DiskDet.StripMovingSupercritical
import DiskDet.StripInputB
import DiskDet.BulkLimit

/-! Almost sure convergence of the bulk projections and the two-mark construction. -/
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

open Readout

theorem projections_ae : ∀ᵐ z ∂(threePoint A h).toMeasure,
    Tendsto (fun n => partialSum (bulk A.e) n (code A localCoefficient z)) atTop
      (𝓝 (split A localCode localCoefficient z).1) := by
  have hf : MeasurePreserving (code A localCoefficient) (threePoint A h).toMeasure
      (SequenceLaw.source 1) := ⟨(continuous_code _ _).measurable,(recover_parts A h).1⟩
  exact hf.quasiMeasurePreserving.ae (Sobolev.bulk_ae A one_pos)

theorem supercritical_two_marks {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    let h₂ : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    let σ := ExtraField.attachTwo (projectedCritical A)
    (selected target (weyl_meas target)
      (disksAt 2 (ExtraField.forgetTwo (ExtraField.withExtraField A q σ))) L).toMeasure =
      (qDisk A (adjustedFamily A h₂) q 2 L.toNNReal).toMeasure.map Palm.localPair :=
  supercritical_law A _ (ExtraField.forgetTwo_attach _) hq hq' hl


end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
