import DiskDet.StripProjection

/-! The boundary construction preserves the null sets off the two ends. -/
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
open Semicircle Real
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure BoundaryPoint
local notation "Flow" => C(ℝ,ℝ)

namespace Projection
variable (p : Projection)

theorem equivalent (a : ℝ) (d : Source) (x : FreeSample) (k : ℕ) :
    (p.lateral a d).part k x ≪ d.raw k x ∧ d.raw k x ≪ (p.lateral a d).part k x := by
  rw [p.lateral_eq]
  refine ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact (tilt k (fullMean p.basis 0 1 x) (p.path x) a).continuous.measurable.coe_nnreal_ennreal.aemeasurable
  · exact ae_of_all _ fun u => (ENNReal.coe_pos.mpr (tilt_pos _ _ _ _ u)).ne'

theorem located (a : ℝ) (d : Source) : Located (p.lateral a d) freeSource :=
  fun k => ae_of_all _ fun x => (p.equivalent a d x k).1.ae_le (ae_restrict_mem (side_meas k))

theorem positive_diffuse (a : ℝ) (d : Source) (x : FreeSample)
    (hp : (d.value x).toMeasure ≠ 0) (hd : NoAtoms (d.value x).toMeasure) :
    (∃ k, (p.lateral a d).part k x ≠ 0) ∧ ∀ k, NoAtoms ((p.lateral a d).part k x) := by
  let μ := (d.value x).toMeasure.map rim.symm
  have hμ : μ ≠ 0 := (Measure.map_ne_zero_iff rim.symm.continuous.measurable.aemeasurable).mpr hp
  haveI : NoAtoms μ := by
    constructor
    intro u
    rw [Measure.map_apply rim.symm.continuous.measurable (measurableSet_singleton u)]
    exact ((Set.finite_singleton u).preimage rim.symm.injective.injOn).measure_zero _
  have hr (k : ℕ) : d.raw k x = μ.restrict {u | side k u} := by
    change (band k (d.value x)).toMeasure = _
    rw [band,FiniteMeasure.restrict_measure_eq,FiniteMeasure.toMeasure_map]
  constructor
  · by_contra! hh
    have hz (k : ℕ) : μ {u | side k u} = 0 := by
      rw [← Measure.restrict_eq_zero,← hr,← Measure.measure_univ_eq_zero]
      apply (p.equivalent a d x k).2
      rw [hh]
      rfl
    apply hμ
    apply Measure.measure_univ_eq_zero.mp
    refine measure_mono_null ?_ (measure_union_null (ends_finite.measure_zero μ) (measure_iUnion_null hz))
    intro u _
    by_cases hu : regular u
    · exact Or.inr (mem_iUnion.mpr ⟨⌊|time u.val|⌋₊,hu.1,hu.2,
        Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩)
    · exact Or.inl hu
  · intro k
    constructor
    intro u
    apply (p.equivalent a d x k).1
    rw [hr]
    exact measure_mono_null (inter_subset_left (s := {u})) (measure_singleton u) |>
      fun he => (Measure.restrict_apply (measurableSet_singleton u)).trans he

theorem endpoint :
    ∀ᵐ x ∂freeSource, (∃ k, (p.lateral 2 high).part k x ≠ 0) ∧
      ∀ k, NoAtoms ((p.lateral 2 high).part k x) := by
  filter_upwards [critical_geometry] with x hx
  exact p.positive_diffuse _ _ x (fun h => hx.1 (FiniteMeasure.toMeasure_injective h)) hx.2.1

end Projection
end Fixed
end Radius
end DiskDet.TripleAction.Strip
