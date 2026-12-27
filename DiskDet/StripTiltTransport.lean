import DiskDet.StripTiltMove

/-! Every measurable first-chaos variable changes by the predicted covariance under the same transport. -/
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

theorem move_preserving (u : ℝ) : MeasurePreserving (L.move u) (L.law u) freeSource := by
  refine ⟨L.move_meas u,?_⟩
  have he := congrArg (Measure.map (@Prod.fst Ω ℝ)) (L.move_joint u L.hm L.linear)
  rw [Measure.map_map measurable_fst ((L.move_meas u).prodMk (L.hm.sub measurable_const)),
    Measure.map_map measurable_fst (show Measurable (fun ω => (ω,L.Y ω)) from measurable_id.prodMk L.hm)] at he
  exact he.trans Measure.map_id

theorem move_eval (u : ℝ) {X : Ω → ℝ} (hm : Measurable X) (h : LinearNoise X) :
    ∀ᵐ ω ∂L.law u, X (L.move u ω) = X ω - u * covariance X L.Y freeSource := by
  have h₁ : ∀ᵐ z ∂freeSource.map (fun ω => (ω,X ω)), X z.1 = z.2 := by
    apply (ae_map_iff (measurable_id.prodMk hm).aemeasurable
      (measurableSet_eq_fun (hm.comp measurable_fst) measurable_snd)).mpr
    exact ae_of_all _ fun _ => rfl
  rw [← L.move_joint u hm h] at h₁
  exact ae_of_ae_map ((L.move_meas u).prodMk (hm.sub measurable_const)).aemeasurable h₁

theorem of_move {F : Ω → W} (hm : Measurable F) (u : ℝ)
    (h : ∀ᵐ ω ∂L.law u, F (L.move u ω) = F ω) :
    (L.law u).map F = freeSource.map F := by
  rw [← (L.move_preserving u).map_eq,Measure.map_map hm (L.move_meas u)]
  exact Measure.map_congr (EventuallyEq.symm h)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
