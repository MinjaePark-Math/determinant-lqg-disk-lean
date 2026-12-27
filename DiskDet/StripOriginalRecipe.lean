import DiskDet.StripOriginalVersions

/-! The original disk specified by local boundary limits, independent halves and mass bias. -/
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

namespace Original

open FunctionField HarmonicMass

/-- The bias is a power of the total rescaled length. The logarithmic
shift uses that same total. All output laws below are finite measures. -/
def recipe (a : ℝ) (ν : ProbabilityMeasure Pair) : Measure Pair :=
  let ρ := (records ν).toMeasure
  let w := fun x : Sample => ENNReal.ofReal (x.1 ^ (4 / a^2 - 1 : ℝ))
  (ρ.withDensity (DiskDet.Boundary.normalize ρ w)).map (ambient ∘ unit a)

theorem recipe_eq {ν : ProbabilityMeasure Pair} (h : Valid a (records ν)) :
    recipe a ν = (embed (disk h)).toMeasure := by
  rw [embed,ProbabilityMeasure.toMeasure_map,disk,ProbabilityMeasure.toMeasure_map,
    Measure.map_map ambient_cont.measurable (unit_meas a)]
  rfl

def SubcriticalDisk (ha : a ∈ Ioo (0:ℝ) 2) (ν : ProbabilityMeasure Pair) : Prop :=
  ∃ (P : ProbabilityMeasure Motion) (μ : BoundaryLaw)
    (hm : Measurable (realize A a (scale a) μ)),
    Conditioned A ha P ∧ (∀ᵐ g ∂P.toMeasure, LowChaos A a g μ) ∧
    ν.toMeasure = recipe a (withLength A a P (scale a) μ hm)

def CriticalDisk (ν : ProbabilityMeasure Pair) : Prop :=
  ∃ (μ : BoundaryLaw) (hm : Measurable (realize A 2 1 μ)),
    (∀ᵐ g ∂(bessel A).toMeasure, HighChaos A g μ) ∧
    ν.toMeasure = recipe 2 (withLength A 2 (bessel A) 1 μ hm)

theorem realizes_low (ha : a ∈ Ico (2-1/128:ℝ) 2) :
    SubcriticalDisk A (interior ha) (embed (law A ha)) := by
  let P := centeredLaw A (interior ha)
  let μ : BoundaryLaw := fun x => unscaled A a (lengthLimit (interior ha) x.1) x.1 x.2
  have hr : realize A a (scale a) μ = direct A a (low (interior ha)) := by
    funext x
    exact Prod.ext rfl (congrArg clip (scaled A (interior ha) x.1 x.2).symm)
  have hm : Measurable (realize A a (scale a) μ) := hr.symm ▸ direct_meas A (interior ha).1 _
  have hc : ∀ᵐ g ∂P.toMeasure, LowChaos A a g μ :=
    ae_of_all _ fun g _ hv ht => chaos_low A (interior ha) hv ht g
  refine ⟨P,μ,hm,centered_conditioned A _,hc,?_⟩
  rw [low_version A (interior ha) _ hm hc,recipe_eq (valid A ha (centered_conditioned A _))]
  rfl

theorem realizes_high : CriticalDisk A (embed (critical A)) := by
  let μ : BoundaryLaw := fun x => directLength A 2 high x.1 x.2
  have hr : realize A 2 1 μ = direct A 2 high := by
    funext x
    exact Prod.ext rfl (congrArg clip (one_smul ℝ≥0∞ (μ x)))
  have hm : Measurable (realize A 2 1 μ) := hr.symm ▸ direct_meas A (by norm_num : (0:ℝ) < 2) _
  have hc : ∀ᵐ g ∂(bessel A).toMeasure, HighChaos A g μ :=
    ae_of_all _ fun g _ hb ht => chaos_high A hb ht g
  refine ⟨μ,hm,hc,?_⟩
  rw [high_version A _ hm hc,recipe_eq (valid_critical A)]
  rfl

theorem unique_low (ha : a ∈ Ico (2-1/128:ℝ) 2) {ν : ProbabilityMeasure Pair}
    (h : SubcriticalDisk A (interior ha) ν) : ν = embed (law A ha) := by
  obtain ⟨P,μ,hm,hp,hc,hν⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  have he : subcritical A ha hp = law A ha := by
    unfold law
    rw [subcritical_eq,subcritical_eq]
  rw [hν,low_version A (interior ha) _ hm hc,recipe_eq (valid A ha hp),← he]
  rfl

theorem unique_high {ν : ProbabilityMeasure Pair}
    (h : CriticalDisk A ν) : ν = embed (critical A) := by
  obtain ⟨μ,hm,hc,hν⟩ := h
  apply ProbabilityMeasure.toMeasure_injective
  rw [hν,high_version A _ hm hc,recipe_eq (valid_critical A)]
  rfl

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
