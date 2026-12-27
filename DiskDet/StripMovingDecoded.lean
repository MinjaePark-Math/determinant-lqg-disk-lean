import DiskDet.StripMovingPairReader

/-! Comparing the record calculation with the original field and unclipped boundary length. -/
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

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

theorem paired_length : ∀ᵐ ω ∂freeSource, ∀ d : ℝ,
    localLength a (paired ha (ω.2,d)).2 = twoLength ha (ω,d) := by
  filter_upwards [pole_measure ha] with ω hw d
  change scale a • (Palm.stretch a d • (twoRecord ha ω.2).2).map rim.symm = _
  rw [Measure.map_smul,smul_smul,scale_mul,hw,twoRecord,twice_measure]
  rfl

theorem direct_field : ∀ᵐ ω ∂freeSource, ∀ d : ℝ,
    (decoded A a ω.1 (paired ha (ω.2,d))).1 = twoPoles A a (ω,d) := by
  filter_upwards [second.quasiMeasurePreserving.ae Palm.toH_plain] with ω hw d
  have hh : Palm.toH (fun i => Palm.observe ω.2 i + d) = harmonicDistribution ω.2 + d • oneImage :=
    hw d
  rw [decoded,localPair,stripOut_paired,hh,twoPoles,diskSample]
  simp only [freeBulk,freeHarmonic,map_add,add_assoc]

theorem read_mass (μ : Measure U) (s : Set B) (hs : MeasurableSet s) :
    localLength a μ s = scale a * μ (rim.symm ⁻¹' s) := by
  rw [localLength,Measure.smul_apply,smul_eq_mul,Measure.map_apply rim.symm.continuous.measurable hs]

theorem original_score (F : Pair → ℝ≥0∞) : ∀ᵐ ω ∂freeSource, ∀ d : ℝ,
    windowTest a F (truncate (polePair A ha (ω,d))) =
      scoreRecord a (scale a) (fun v => F (decoded A a ω.1 v)) (paired ha (ω.2,d)) := by
  filter_upwards [paired_length ha,direct_field A ha,pole_mass ha] with ω hl hf hm d
  let p := paired ha (ω.2,d)
  have he : decoded A a ω.1 p = truncate (polePair A ha (ω,d)) :=
    Prod.ext (hf d) (congrArg clip (hl d))
  have hh : (finite (decoded A a ω.1 p).2).toMeasure = localLength a p.2 :=
    clip_spec (by rw [show localLength a p.2 = _ from hl d]; exact (hm d).2)
  rw [← he,windowTest,sliceMass,perimeterMass,hh,read_mass _ _ region_meas,
    read_mass _ _ MeasurableSet.univ,preimage_univ]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
