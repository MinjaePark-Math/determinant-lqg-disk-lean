import DiskDet.StripRebuildField

/-! An integral identity for the two-pole law of the field and the entire boundary length, including the additive constant. -/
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


def pair (a : ℝ) (x : Data × Motion) := (field a x,length a x)

theorem pair_meas (a : ℝ) : Measurable (pair a) :=
  (field_meas a).prodMk (length_meas a)

theorem pair_free (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :
    pair a (lateral A ha z.1,absolutePath A (drift a) z) = freePair A ha z :=
  Prod.ext (field_free A ha z) (length_free A ha z)

theorem pole_disintegration (ha : a ∈ Ioo (0:ℝ) 2)
    {F : LocalDual × Measure B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (polePair A ha z) ∂infinite a) =
      peakMass A ha * ∫⁻ y, ∫⁻ g, ∫⁻ c, ∫⁻ b : ℝ, F (pair a (y,along b (raisePath g c)))
        ∂volume ∂constantMeasure (drift a) ∂(centeredLaw A ha).toMeasure
          ∂freeSource.map (lateral A ha) := by
  refine Eq.trans ?_ (joint_radial A ha (lateral_meas A ha) (lateral_indep A ha)
    (hf.comp (pair_meas a)))
  simp only [Function.comp_apply,pair_free]
  rw [← lintegral_map hf (polePair_meas A ha),← joint_pole_law A ha,
    lintegral_map' hf.aemeasurable (freePair_ae A ha)]

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
