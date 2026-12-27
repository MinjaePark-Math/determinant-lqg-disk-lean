import DiskDet.StripMovingRecordScale

/-! The marked and unmarked embedding formulas for the semicircle length. -/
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

local notation "Cht" => NearCritical.Chart
open Rechart

open Palm.MarkLimit.Block

open Sobolev.Change
variable (h : a ∈ Ioc (0:ℝ) 2)

def paperLength := dilate (Semicircle.stretch a 0) ∘ lengthFamily A h

theorem paperLength_meas : Measurable (paperLength A h) :=
  (continuous_dilate _).measurable.comp (lengthFamily_meas A h)

def paperConstant := scaleConstant a (constantFamily A h) (Semicircle.stretch a 0)

theorem paperConstant_pos : 0 < paperConstant A h :=
  scaleConstant_pos a (family_positive A h) (stretch_pos _ _)

theorem harmonic_records :
    leftLaw target (boundaryCharge a) (paperLength_meas A h) =
      (TripleAction.records target (paperConstant A h) (2+4/a^2) (harmonicFamily A h)).map
        (chartRecord target a) := by
  have he := marked_harmonic_records target A h.1 (family_harmonic A h)
    (lengthFamily_meas A h) (family_law A h).1
  have ht := left_stretch A target (charge_positive h.1) (lengthFamily_meas A h) (stretch_pos a 0)
  rw [he,moved_records target h.1 (family_positive A h) (stretch_pos a 0)] at ht
  exact ht.symm

theorem marked_embedding :
    MarkedFormula target a (paperConstant A h) (harmonicFamily A h) (paperLength A h) := by
  intro B₀ D p hp F hf
  rw [perimeter_exponent h.1 (show boundaryCharge a = 2/a+a/2 from rfl)]
  exact full_product target B₀ D a _ _ _ hp (charge_positive h.1)
    (paperLength_meas A h) (harmonic_records A h) hf

theorem uniform_embedding :
    DiskConclusions target a (paperConstant A h) (harmonicFamily A h) (paperLength A h) :=
  consequences target h.1 (marked_embedding A h)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
