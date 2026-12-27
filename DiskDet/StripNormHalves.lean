import DiskDet.StripBrownianHalves
import DiskDet.StripRearrange
import DiskDet.StripAssembledLaw

/-! Independence of the two full half paths of the drifted three-dimensional norm. -/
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
abbrev Three := Motion × Motion × Motion

def normTriple (d : ℝ) (z : Three) : Motion :=
  normPath d (z.1.prodMk (z.2.1.prodMk z.2.2))

theorem triple_meas (d : ℝ) : Measurable (normTriple d) := by
  apply (norm_meas d).comp
  let ev := fun f : Trajectory => fun q : ℚ => f (q:ℝ)
  have he : MeasurableEmbedding ev := by
    apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
    intro f g h
    exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))
  apply he.measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro q
  have hh : Measurable (fun f : Motion => f (q:ℝ)) := (continuous_eval_const _).measurable
  exact (hh.comp measurable_fst).prodMk
    ((hh.comp measurable_snd.fst).prodMk (hh.comp measurable_snd.snd))

def plus (g : Motion) : Motion where
  toFun t := g |t|
  continuous_toFun := g.continuous.comp continuous_abs

def minus (g : Motion) : Motion where
  toFun t := g (-|t|)
  continuous_toFun := g.continuous.comp continuous_abs.neg

theorem plus_meas : Measurable plus :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    (continuous_eval_const |(i:ℝ)|).measurable)

theorem minus_meas : Measurable minus :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i =>
    (continuous_eval_const (-|(i:ℝ)|)).measurable)

def liftThree (X : Ω → Motion) := Prod.map X (Prod.map X X)

theorem plus_norm (A : SmoothBasis) (d : ℝ) :
    plus ∘ (normPath d ∘ liftPath A) = normTriple d ∘ liftThree (forward A) := by
  funext ω
  apply ContinuousMap.ext
  intro t
  simp only [Function.comp_apply,plus,normPath,liftPath,liftThree,normTriple,
    ContinuousMap.coe_mk,radialValue,abs_abs]
  rfl

theorem minus_norm (A : SmoothBasis) (d : ℝ) :
    minus ∘ (normPath d ∘ liftPath A) = normTriple d ∘ liftThree (backward A) := by
  funext ω
  apply ContinuousMap.ext
  intro t
  simp only [Function.comp_apply,minus,normPath,liftPath,liftThree,normTriple,
    ContinuousMap.coe_mk,radialValue,abs_neg,abs_abs]
  rfl

theorem norm_independent (A : SmoothBasis) (a : ℝ) :
    IndepFun plus minus (normLaw A a) := by
  have hf := forward_meas A
  have hg := backward_meas A
  have hi := independent_halves A
  have hh : IndepFun (liftThree (forward A)) (liftThree (backward A)) tripleLaw :=
    parallel hf hg (hf.prodMap hf) (hg.prodMap hg) hi (parallel hf hg hf hg hi hi)
  have h := hh.comp (triple_meas (drift a)) (triple_meas (drift a))
  rw [← plus_norm,← minus_norm] at h
  have hm := (norm_meas (drift a)).comp (lift_meas A)
  rw [normLaw,driver,Measure.map_map (norm_meas _) (lift_meas A),
    indepFun_iff_map_prod_eq_prod_map_map plus_meas.aemeasurable minus_meas.aemeasurable,
    Measure.map_map (plus_meas.prodMk minus_meas) hm,Measure.map_map plus_meas hm,
    Measure.map_map minus_meas hm]
  exact (indepFun_iff_map_prod_eq_prod_map_map (plus_meas.comp hm).aemeasurable
    (minus_meas.comp hm).aemeasurable).mp h

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
