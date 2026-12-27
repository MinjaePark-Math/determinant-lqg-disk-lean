import DiskDet.StripNormHalves

/-! The two complete halves of the norm process have the same law. -/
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
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)


open Reconstruct

theorem half_law (A : SmoothBasis) :
    freeSource.map (forward A) = freeSource.map (backward A) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hr := eval_embed.measurable.comp (forward_meas A)
  have hs := eval_embed.measurable.comp (backward_meas A)
  rw [Measure.map_map eval_embed.measurable (forward_meas A),
    Measure.map_map eval_embed.measurable (backward_meas A)]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => (freeSource.map (rationalEval ∘ backward A)).map (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hr,Measure.map_map hm hs]
  let t := fun i : J => |(i.val:ℝ)|
  let X := fun i => DiameterGreen.radial A (t i)
  let Y := fun i => DiameterGreen.radial A (-t i)
  have he : freeSource.map (fun ω i => X i ω) = freeSource.map (fun ω i => Y i ω) := by
    apply linear_law (X := X) (Y := Y) (fun _ => radial_meas A _) (fun _ => radial_meas A _)
      (fun _ => radial_memLp A _) (fun _ => radial_memLp A _)
      (fun _ => radial_linear A _) (fun _ => radial_linear A _)
    intro i j
    unfold X Y
    rw [radial_cov,radial_cov,abs_neg,abs_neg,neg_sub_neg,abs_sub_comm]
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr fun i => modification A (t i)] with ω h
    funext i
    exact h i
  filter_upwards [ae_all_iff.mpr fun i => modification A (-t i)] with ω h
  funext i
  exact (h i).symm

theorem triple_law {X : Ω → Motion} (hx : Measurable X) : tripleLaw.map (liftThree X) =
    (freeSource.map X).prod ((freeSource.map X).prod (freeSource.map X)) := by
  rw [Measure.map_prod_map _ _ hx hx,Measure.map_prod_map _ _ hx (hx.prodMap hx)]
  rfl

theorem norm_symmetric (A : SmoothBasis) (a : ℝ) :
    (normLaw A a).map plus = (normLaw A a).map minus := by
  have hm := (norm_meas (drift a)).comp (lift_meas A)
  have h {X : Ω → Motion} (hx : Measurable X) : Measurable (liftThree X) :=
    hx.prodMap (hx.prodMap hx)
  rw [normLaw,driver,Measure.map_map (norm_meas _) (lift_meas A),
    Measure.map_map plus_meas hm,Measure.map_map minus_meas hm,plus_norm,minus_norm,
    ← Measure.map_map (triple_meas _) (h (forward_meas A)),
    ← Measure.map_map (triple_meas _) (h (backward_meas A)),
    triple_law (forward_meas A),triple_law (backward_meas A),half_law A]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
