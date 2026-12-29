import DiskDet.StripMovingMarkedEmbedding
import DiskDet.EndpointHarmonicReadout

/-! Proposition 4.11 in the length convention of the manuscript. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Paper
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge Sobolev.Change
open Palm.MarkLimit.Block
open Strip.Radius.Fixed.Reconstruct.Moving (harmonicFamily paperConstant paperLength
  paperConstant_pos paperLength_meas harmonic_part marked_embedding uniform_embedding)
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

open HarmonicDecoder
theorem length_shift :
    ShiftLaw (boundaryCharge a) (ModeChange.speed (boundaryCharge a) a) (paperLength A ha) :=
  scaled_shift (lengthFamily_shift A ha) _

theorem harmonic_readout (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) :
    ∃ R : LocalDual → Perimeter, Measurable R ∧
      ∀ᵐ z ∂(harmonicFamily A ha).toMeasure, ∀ L : ℝ, 0 < L →
        let x := putLength L (coefficients a L,z)
        R (removeAverage x.1) =
          dilate (multiplier (ModeChange.speed (boundaryCharge a) a) (-(localRead average x.1))) x.2 := by
  obtain ⟨K,g,hK,hg⟩ := choose_chart target A ha.1 (harmonic_part A ha)
    (paperLength_meas A ha) (length_shift A ha) (Strip.Radius.Fixed.Reconstruct.Moving.marked_embedding A ha)
  let s := ModeChange.speed (boundaryCharge a) a
  refine ⟨inChart target g s (paperLength A ha),inChart_meas _ _ _ (paperLength_meas A ha),?_⟩
  filter_upwards [hg] with z hz L hL
  rw [inChart_perimeter target g ha.1 hK] at hz
  have hunit := cancel_dilate (Real.toNNReal_pos.mpr hK) hz
  let v := (putLength L (coefficients a L,z)).1
  have hv : removeAverage v = v + (-(localRead average v)) • localCode oneImage := by
    rw [removeAverage,sub_eq_add_neg]
    exact congrArg (v + ·) (_root_.neg_smul (localRead average v) (localCode oneImage)).symm
  dsimp only
  rw [hv,inChart_shift]
  unfold v s
  rw [inChart_perimeter target g ha.1 hL,hunit]
  rfl


end DiskDet.TripleAction.Paper
