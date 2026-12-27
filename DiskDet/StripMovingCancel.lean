import DiskDet.StripMovingExistence

/-! Canceling the two window normalizations for arbitrary nonnegative disk observables. -/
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

def viewUnit (a : ℝ) (F : NearCritical.Chart → ℝ≥0∞) (x : Pair) :=
  F (unit a (record x))

theorem viewUnit_meas (a : ℝ) {F : NearCritical.Chart → ℝ≥0∞} (hf : Measurable F) :
    Measurable (viewUnit a F) := hf.comp ((unit_meas a).comp record_meas)

theorem average_disk {F : NearCritical.Chart → ℝ≥0∞} (hf : Measurable F) :
    average A ha (viewUnit a F) = average A ha (fun _ => 1) *
      ∫⁻ z, F z ∂(fullDisk A ha).toMeasure := by
  have h := Moving.valid A ha
  have hu : Measurable (fun x => F (unit a x)) := hf.comp (unit_meas a)
  have hm : Measurable (fun x => ENNReal.ofReal (Strip.weight a x)) :=
    (Strip.weight_meas a).ennreal_ofReal
  rw [average_one,h.mass,fullDisk,disk,ProbabilityMeasure.toMeasure_map,
    lintegral_map hf (unit_meas a),← smul_eq_mul,← lintegral_smul_measure,
    ← unnormalize h,lintegral_withDensity_eq_lintegral_mul _ hm hu,records,
    ProbabilityMeasure.toMeasure_map]
  simp only [Pi.mul_apply]
  rw [lintegral_map (hm.mul hu) record_meas]
  rfl

theorem identify_test {F : NearCritical.Chart → ℝ≥0∞} (hf : Measurable F)
    (hs : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure, Stable a (viewUnit a F) x)
    {r : ℝ≥0∞} (hr : TargetMean ha (scale a) (testBulk A a (viewUnit a F))
      (insertionMass ha * r)) :
    (∫⁻ z, F z ∂(fullDisk A ha).toMeasure) = r := by
  have h := balance A ha (viewUnit_meas a hf) hs hr
  have hv := Moving.valid A ha
  have hm := (average_one A ha).trans hv.mass
  have hn := mul_ne_zero (Palm.factor_pos a left right).ne'
    (mul_ne_zero (peakMass_ne A ha) (show average A ha (fun _ => 1) ≠ 0 by
      rw [hm]; exact (ENNReal.ofReal_pos.mpr hv.mean_pos).ne'))
  have ht := ENNReal.mul_ne_top (Palm.factor_finite a left right)
    (ENNReal.mul_ne_top (peakMass_finite_all A ha) (mean_finite A ha))
  apply (ENNReal.mul_right_inj hn ht).mp
  rw [average_disk A ha hf] at h
  rw [mul_assoc,mul_assoc,h,balance_one A ha]
  simp only [mul_assoc]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
