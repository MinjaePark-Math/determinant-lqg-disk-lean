import DiskDet.StripMovingUnit

/-! Invariant observations and the law in the three-point chart. -/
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

theorem stable_fresh {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    ∀ᵐ x ∂(assembled A a (low ha)).toMeasure,
    Stable a (viewUnit a (resample a target F)) x := by
  filter_upwards [no_atoms A ha,nonzero A ha] with x hx hn b d
  haveI := normalized_noAtoms (a := a) hn hx
  have hp : finite (verticalDisk a d x).2 ≠ 0 := by
    change (exp (a/2*d)).toNNReal • finite x.2 ≠ 0
    intro h
    have he := congrArg ((exp (a/2*d)).toNNReal⁻¹ • ·) h
    dsimp only at he
    rw [inv_smul_smul₀ (toNNReal_pos.mpr (exp_pos _)).ne',smul_zero] at he
    exact hn he
  change resample a target F (normalized a (shiftDisk a target b (verticalDisk a d x))) =
    resample a target F (normalized a x)
  rw [shiftDisk,normalized_move ha.1 _ _ _ hp,normalized_vertical ha.1 _ _ hn,
    resample_invariant ha.1 _ _ _ hf]

theorem fresh_integral (a : ℝ) (ν : ProbabilityMeasure Cht) {F : Cht → ℝ≥0∞}
    (hf : Measurable F) :
    (∫⁻ z, F z ∂(representative target (weyl_meas target) a ν).toMeasure) =
      ∫⁻ z, resample a target F z ∂ν.toMeasure := by
  rw [representative,ProbabilityMeasure.toMeasure_map,
    lintegral_map hf (unitImage_meas target (weyl_meas target) a)]
  exact Measure.lintegral_compProd (μ := ν.toMeasure) (κ := unitDraws)
    (hf.comp (unitImage_meas target (weyl_meas target) a))

theorem compare_fresh (ν : ProbabilityMeasure Cht)
    (he : ∀ F : Cht → ℝ≥0∞, Measurable F →
      TargetMean ha (scale a) (testBulk A a (viewUnit a (resample a target F)))
        (insertionMass ha * ∫⁻ z, resample a target F z ∂ν.toMeasure)) :
    representative target (weyl_meas target) a (fullDisk A ha) =
      representative target (weyl_meas target) a ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral
  intro F hf
  rw [fresh_integral _ _ hf,fresh_integral _ _ hf]
  exact identify_test A ha (resample_meas a target hf) (stable_fresh A ha hf) (he F hf)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
