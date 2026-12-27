import DiskDet.StripMovingNormalization

/-! Finiteness of the subcritical bias and existence of the normalized disk at every charge. -/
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

theorem mean_finite : average A ha (fun _ => 1) ≠ ∞ := by
  have he := balance_one A ha
  have hf : geometry * (scale a * (Palm.coefficient a * insertionMass ha)) ≠ ∞ :=
    ENNReal.mul_ne_top (geometry_finite A) (ENNReal.mul_ne_top (scale_good ha.2).2
      (ENNReal.mul_ne_top (Palm.coefficient_finite a) (insertion_good ha).2))
  intro h
  rw [h,ENNReal.mul_top (peakMass_ne A ha),ENNReal.mul_top (Palm.factor_pos a left right).ne'] at he
  exact hf he.symm

theorem valid : Valid a (records (assembled A a (low ha))) := by
  have hp := records_positive (nonzero A ha)
  refine ⟨hp,(Strip.weight_meas a).aestronglyMeasurable,?_⟩
  have hn := hp.mono fun x hx => (Real.rpow_pos_of_pos hx (exponent a)).le
  apply (hasFiniteIntegral_iff_ofReal (f := Strip.weight a) hn).mpr
  rw [← average_one]
  exact lt_top_iff_ne_top.mpr (mean_finite A ha)

theorem raw_valid {P : ProbabilityMeasure Motion} (h : Original.Conditioned A ha P) :
    Valid a (records (Original.raw A ha.1 (low ha) P)) := by
  rw [Original.raw_eq A _ _ (Original.conditioned_unique A ha h)]
  exact valid A ha

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
