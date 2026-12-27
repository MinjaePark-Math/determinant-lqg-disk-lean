import DiskDet.StripReattach

/-! Reflection of the free radial coordinate suffices for uniform integrability. -/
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
variable {a : ℝ}

def Reflected (a : ℝ) (d : Source) : Prop :=
  ∃ f, MeasurePreserving f freeSource freeSource ∧
    ∀ᵐ x ∂freeSource, p.path (f x) = -(p.path x) ∧
      (p.lateral a d).part 0 (f x) = (p.lateral a d).part 0 x

theorem reflected_bound (ha : a ∈ Ioo (0:ℝ) 2) (h : p.Reflected a (low ha)) :
    (∫⁻ x, (p.lateral a (low ha)).part 0 x univ ^ (3/4:ℝ) ∂freeSource) ≤
      (∫⁻ x, center p.basis ha x ^ (3/4:ℝ) ∂freeSource) +
      (∫⁻ x, center p.basis ha x ^ (3/4:ℝ) ∂freeSource) := by
  obtain ⟨f,hf,h⟩ := h
  refine twice (center_meas p.basis ha) (MeasurePreserving.id _) hf ?_
  filter_upwards [h] with x hx
  rw [id,← p.recover,← p.recover,addBack,addBack,hx.1,hx.2]
  have hm : Measurable (fun u => ENNReal.ofReal (exp (a/2 * p.path x (stopped 0 u)))) :=
    (measurable_const.mul ((p.path x).continuous.comp (stopped_cont 0)).measurable).exp.ennreal_ofReal
  rw [← lintegral_add_left hm]
  conv_lhs => rw [← one_mul ((p.lateral a (low ha)).part 0 x univ),← lintegral_const]
  apply lintegral_mono
  intro u
  dsimp only [ContinuousMap.neg_apply]
  rw [mul_neg]
  rcases le_total 0 (a/2 * p.path x (stopped 0 u)) with h|h
  · exact le_add_right (ENNReal.one_le_ofReal.mpr (one_le_exp h))
  · exact le_add_left (ENNReal.one_le_ofReal.mpr (one_le_exp (neg_nonneg.mpr h)))

theorem uniform_moment :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2), 2-a ≤ 1/128 →
    p.Reflected a (low ha) → Covered freeSource (p.lateral a (low ha)) →
    ∀ k, (∫⁻ x, (p.lateral a (low ha)).part k x univ ^ (3/4:ℝ) ∂freeSource) ≤ M := by
  obtain ⟨M,hM,hm⟩ := center_moment
  have hd := ENNReal.add_ne_top.mpr ⟨hM,hM⟩
  refine ⟨M+M+(M+M),ENNReal.add_ne_top.mpr ⟨hd,hd⟩,?_⟩
  intro a ha hh hr hc k
  have hu := hm p.basis ha hh
  have hx := (p.reflected_bound ha hr).trans (add_le_add hu hu)
  exact (hc.bound k).trans (add_le_add hx hx)

end Projection
end Fixed
end Radius
end DiskDet.TripleAction.Strip
