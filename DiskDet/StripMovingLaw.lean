import DiskDet.StripMovingAction

/-! The shifted path and the conformal image have the same joint field and perimeter law. -/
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

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

theorem clip_map (p t : Triple) (μ : Measure B) :
    clip (μ.map (TripleAction.circle p t)) = push p t (clip μ) := by
  have hm := (continuous_circle p t).measurable
  have he : μ.map (TripleAction.circle p t) univ = μ univ := by
    rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  apply FiniteMeasure.toMeasure_injective
  change (finite (clip (μ.map (TripleAction.circle p t)))).toMeasure =
    ((finite (clip μ)).map (TripleAction.circle p t)).toMeasure
  rw [FiniteMeasure.toMeasure_map]
  by_cases h : μ univ < ∞
  · rw [clip_spec (he.trans_lt h),clip_spec h]
  rw [clip,clip,dif_neg h,dif_neg (show ¬μ.map (TripleAction.circle p t) univ < ∞ from he ▸ h)]
  change (0 : Measure B) = (0 : Measure B).map _
  rw [Measure.map_zero]

theorem output_move (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple) (b : ℝ) :
    ∀ᵐ ω ∂freeSource, ∀ g : Motion,
    output a (Reconstruct.lateral A ha (move A (dilation b) ω),along b g) =
      shiftDisk a t b (output a (Reconstruct.lateral A ha ω,g)) := by
  filter_upwards [joint A ha t b] with ω h g
  have h₁ := congrArg Prod.fst (h g)
  have h₂ := congrArg Prod.snd (h g)
  exact Prod.ext h₁ ((congrArg clip h₂).trans (clip_map _ _ _))

theorem shifted_joint (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple) (b : ℝ) (g : Motion)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y, F (output a (y,along b g)) ∂freeSource.map (Reconstruct.lateral A ha)) =
      ∫⁻ y, F (shiftDisk a t b (output a (y,g))) ∂freeSource.map (Reconstruct.lateral A ha) := by
  have hm (p : Motion) : Measurable (fun y => output a (y,p)) :=
    (output_meas a).comp measurable_prodMk_right
  have hy := lateral_meas A ha
  have hu : Measurable (fun y => F (output a (y,along b g))) := hf.comp (hm _)
  have hv : Measurable (fun y => F (shiftDisk a t b (output a (y,g)))) :=
    (hf.comp (shift_meas a t b)).comp (hm _)
  rw [lintegral_map hu hy,lintegral_map hv hy]
  have hs := (preserving A (dilation b)).lintegral_comp (hu.comp hy)
  refine hs.symm.trans (lintegral_congr_ae ?_)
  exact (output_move A ha t b).mono fun ω h => congrArg F (h g)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
