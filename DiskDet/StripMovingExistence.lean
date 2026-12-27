import DiskDet.StripMovingValid
import DiskDet.StripInputC

/-! Existence and uniqueness for the original conditioned strip recipe at every subcritical parameter. -/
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

def fullDisk (ha : a ∈ Ioo (0:ℝ) 2) := disk (Moving.valid A ha)

end Moving

namespace Original
open FunctionField HarmonicMass

theorem realizes_all (ha : a ∈ Ioo (0:ℝ) 2) :
    SubcriticalDisk A ha (embed (Moving.fullDisk A ha)) := by
  let P := centeredLaw A ha
  let μ : BoundaryLaw := fun x => unscaled A a (lengthLimit ha x.1) x.1 x.2
  have hr : realize A a (scale a) μ = direct A a (low ha) := by
    funext x
    exact Prod.ext rfl (congrArg clip (scaled A ha x.1 x.2).symm)
  have hm : Measurable (realize A a (scale a) μ) := hr.symm ▸ direct_meas A ha.1 _
  have hc : ∀ᵐ g ∂P.toMeasure, LowChaos A a g μ :=
    ae_of_all _ fun g _ hv ht => chaos_low A ha hv ht g
  have hp : Conditioned A ha P := centered_conditioned A ha
  refine ⟨P,μ,hm,hp,hc,?_⟩
  rw [low_version A ha _ hm hc,raw_eq A _ _ (conditioned_unique A ha hp),
    recipe_eq (Moving.valid A ha)]
  rfl

theorem unique_all (ha : a ∈ Ioo (0:ℝ) 2) {ν : ProbabilityMeasure Pair}
    (h : SubcriticalDisk A ha ν) : ν = embed (Moving.fullDisk A ha) := by
  obtain ⟨P,μ,hm,hp,hc,hν⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  rw [hν,low_version A ha _ hm hc,raw_eq A _ _ (conditioned_unique A ha hp),
    recipe_eq (Moving.valid A ha)]
  rfl

theorem exists_unique_subcritical (ha : a ∈ Ioo (0:ℝ) 2) :
    ∃! ν, SubcriticalDisk A ha ν :=
  ⟨_,realizes_all A ha,fun _ h => unique_all A ha h⟩

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
