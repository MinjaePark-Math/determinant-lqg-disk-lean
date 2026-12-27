import DiskDet.StripMovingGlobal

/-! Proposition 3.5 with the original critical law and the semicircle length convention. -/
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

theorem supercritical_law (σ : ProbabilityMeasure ExtraField.TwoMarked)
    (hσ : ExtraField.forgetTwo σ = projectedCritical A)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    let h₂ : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    (selected target (weyl_meas target)
      (disksAt 2 (ExtraField.forgetTwo (ExtraField.withExtraField A q σ))) L).toMeasure =
      (qDisk A (adjustedFamily A h₂) q 2 L.toNNReal).toMeasure.map Palm.localPair := by
  intro h₂
  rw [adjusted_local A h₂ _ hl]
  apply ExtraField.forget_then_select A σ _ _ hq hq' hl
  rw [hσ,endpoint,harmonicFamily,unitFamily,dif_neg (lt_irrefl (2:ℝ))]

theorem supercritical_rotation {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) (L : ℝ≥0) :
    let h₂ : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    let μ := (gaussianLaw A.e).toMeasure
    (qDisk A (adjustedFamily A h₂) q 2 L).toMeasure.map (liouvillePair q) =
      ((adjustedFamily A h₂).toMeasure.prod (μ.prod μ)).map (Sobolev.supercritical q L) := by
  intro h₂ μ
  exact Sobolev.supercritical_disk A (adjustedFamily A h₂) L hq hq'

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
