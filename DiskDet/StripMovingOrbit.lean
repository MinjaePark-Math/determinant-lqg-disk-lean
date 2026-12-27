import DiskDet.StripMovingIntegral

/-! Two-pole measure as the conformal orbit of the disk centered at its maximum. -/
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

def truncate (z : Uncut) : Pair := (z.1,clip z.2)

theorem truncate_meas : Measurable truncate :=
  measurable_fst.prodMk (clip_meas.comp measurable_snd)

theorem whole_orbit (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (truncate (polePair A ha z)) ∂infinite a) =
      peakMass A ha * ∫⁻ b : ℝ, ∫⁻ c, ∫⁻ x, F (shiftDisk a t b (verticalDisk a c x))
        ∂(assembled A a (low ha)).toMeasure ∂constantMeasure (drift a) ∂volume := by
  have h := pole_norm A ha (hf.comp truncate_meas)
  refine h.trans (congrArg (peakMass A ha * ·) ?_)
  refine (switch a (freeSource.map (Reconstruct.lateral A ha)) (normLaw A a) hf).trans ?_
  exact lintegral_congr fun b => lintegral_congr fun c => fixed_peak A ha t b c hf

theorem conditioned_orbit (ha : a ∈ Ioo (0:ℝ) 2) (t : Triple)
    {P : ProbabilityMeasure Motion} (hp : Original.Conditioned A ha P)
    {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F (truncate (polePair A ha z)) ∂infinite a) =
      peakMass A ha * ∫⁻ b : ℝ, ∫⁻ c, ∫⁻ x, F (shiftDisk a t b (verticalDisk a c x))
        ∂(Original.raw A ha.1 (low ha) P).toMeasure ∂constantMeasure (drift a) ∂volume := by
  rw [Original.raw_eq A ha.1 _ (Original.conditioned_unique A ha hp)]
  exact whole_orbit A ha t hf

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
