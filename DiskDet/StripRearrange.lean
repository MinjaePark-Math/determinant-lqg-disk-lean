import DiskDet.StripTiltTransport

/-! Rearrange two independent pairs as two independent vectors of observations. -/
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


variable {U V X Y : Type*} [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace X] [MeasurableSpace Y]

theorem rearrange (P : Measure U) (Q : Measure V) (R : Measure X) (S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    MeasurePreserving (fun z : (U × V) × (X × Y) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((P.prod Q).prod (R.prod S)) ((P.prod R).prod (Q.prod S)) := by
  have h₁ := measurePreserving_prodAssoc P Q (R.prod S)
  have h₂ := MeasurePreserving.symm _ (measurePreserving_prodAssoc Q R S)
  have h₃ : MeasurePreserving Prod.swap (Q.prod R) (R.prod Q) := Measure.measurePreserving_swap
  have h₄ := (measurePreserving_prodAssoc R Q S).comp ((h₃.prod (MeasurePreserving.id S)).comp h₂)
  have h₅ := MeasurePreserving.symm _ (measurePreserving_prodAssoc P R (Q.prod S))
  exact h₅.comp (((MeasurePreserving.id P).prod h₄).comp h₁)

theorem parallel {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : U → X} {r s : V → Y} (hf : Measurable f) (hg : Measurable g)
    (hr : Measurable r) (hs : Measurable s) (h : IndepFun f g P) (k : IndepFun r s Q) :
    IndepFun (Prod.map f r) (Prod.map g s) (P.prod Q) := by
  have h₁ : MeasurePreserving (fun z => (f z,g z)) P ((P.map f).prod (P.map g)) :=
    ⟨hf.prodMk hg,(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp h⟩
  have h₂ : MeasurePreserving (fun z => (r z,s z)) Q ((Q.map r).prod (Q.map s)) :=
    ⟨hr.prodMk hs,(indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hs.aemeasurable).mp k⟩
  letI := Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := P) hg.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := Q) hr.aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := Q) hs.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMap hr).aemeasurable
    (hg.prodMap hs).aemeasurable,← Measure.map_prod_map _ _ hf hr,← Measure.map_prod_map _ _ hg hs]
  exact ((rearrange _ _ _ _).comp (h₁.prod h₂)).map_eq

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
