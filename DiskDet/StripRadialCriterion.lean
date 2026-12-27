import DiskDet.StripNormSymmetry
import DiskDet.StripPeakSymmetry

/-! The centered radial comparison reduces to independence at the maximum and a one-sided law. -/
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

theorem peak_symmetric (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure.map plus = (centeredLaw A ha).toMeasure.map minus := by
  change _ = (centeredLaw A ha).toMeasure.map (plus ∘ Grid.reverse)
  rw [← Measure.map_map plus_meas reverse_meas,centered_symmetric]

def splitPath (g : Motion) := (plus g,minus g)

theorem split_embed : MeasurableEmbedding splitPath := by
  apply (plus_meas.prodMk minus_meas).measurableEmbedding
  intro f g h
  apply ContinuousMap.ext
  intro t
  rcases le_total 0 t with ht|ht
  · have he := congrArg (fun z : Motion × Motion => z.1 t) h
    simpa only [plus,ContinuousMap.coe_mk,abs_of_nonneg ht] using he
  have he := congrArg (fun z : Motion × Motion => z.2 t) h
  simpa only [minus,ContinuousMap.coe_mk,abs_of_nonpos ht,neg_neg] using he

theorem radial_criterion (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure = normLaw A a ↔
      IndepFun plus minus (centeredLaw A ha).toMeasure ∧
        (centeredLaw A ha).toMeasure.map plus = (normLaw A a).map plus := by
  constructor
  · intro h
    rw [h]
    exact ⟨norm_independent A a,rfl⟩
  rintro ⟨h,he⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap splitPath)
    (Measure.map splitPath) from fun μ => split_embed.comap_map μ)
  unfold splitPath
  rw [(indepFun_iff_map_prod_eq_prod_map_map plus_meas.aemeasurable minus_meas.aemeasurable).mp h,
    (indepFun_iff_map_prod_eq_prod_map_map plus_meas.aemeasurable minus_meas.aemeasurable).mp
      (norm_independent A a),← peak_symmetric,← norm_symmetric,he]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
