import DiskDet.StripRadialLaw

/-! The centered Brownian construction and the radial norm construction agree, jointly with the lateral field and lengths. -/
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


open DiameterGreen.Grid.Contest.Crossing.Transfer.Moments.Shape

theorem centered_eq_norm (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure = normLaw A a :=
  DiameterGreen.Grid.Contest.Crossing.Transfer.Moments.Shape.radial_law A ha

theorem assembled_centered (ha : a ∈ Ioo (0:ℝ) 2) :
    (assembled A a (low ha)).toMeasure =
      ((freeSource.map (lateral A ha)).prod (centeredLaw A ha).toMeasure).map (output a) :=
  assembled_of_centered A ha (centered_eq_norm A ha)

theorem pole_norm (ha : a ∈ Ioo (0:ℝ) 2)
    {F : LocalDual × Measure B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (polePair A ha z) ∂infinite a) =
      peakMass A ha * ∫⁻ y, ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (pair a (y,along b (raisePath g c)))
        ∂volume ∂constantMeasure (drift a) ∂normLaw A a
          ∂freeSource.map (lateral A ha) := by
  rw [pole_disintegration A ha hf,centered_eq_norm A ha]

theorem radial_norm (ha : a ∈ Ioo (0:ℝ) 2)
    {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ f, F f ∂radialMeasure A (drift a)) =
      peakMass A ha * ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (along b (raisePath g c))
        ∂volume ∂constantMeasure (drift a) ∂normLaw A a := by
  rw [radial_decomposition A ha hf,centered_eq_norm A ha]
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
