import DiskDet.StripMovingWindow

/-! The subcritical raw perimeter has no atoms, including at the two ends of the strip. -/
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

theorem no_atoms : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure,
    NoAtoms (finite x.2).toMeasure := by
  let b := paths.bands ((projection A).lateral a (low ha)) a
  have hf := original_meas (projection A).Y_meas (measurable_id (α := Trajectory)) a
  have hn := nonzero A ha
  have hfin : ∀ᵐ x ∂freeSource.prod (driver A), IsFiniteMeasure (b.tail a 0 x) := by
    have h := hn
    rw [assembled,Bands.joint,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk] at h
    filter_upwards [ae_of_ae_map (hf.prodMk (b.total_meas a)).aemeasurable h] with x hx
    change finite (clip (b.tail a 0 x)) ≠ 0 at hx
    by_cases hh : b.tail a 0 x univ < ∞
    · exact ⟨hh⟩
    rw [clip,dif_neg hh] at hx
    exact (hx rfl).elim
  have hd := (projection A).subcritical ha
  have hc := b.normalized_diffuse a freeSource (driver A) hf hfin
    (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2)
  rw [records,ProbabilityMeasure.toMeasure_map] at hc
  filter_upwards [hn,ae_of_ae_map record_meas.aemeasurable hc] with x hx he
  change NoAtoms (finite x.2).normalize.toMeasure at he
  rw [normalized_eval _ hx] at he
  constructor
  intro z
  have hz := he.measure_singleton z
  rw [Measure.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

theorem regular_perimeter : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure,
    ∀ᵐ u ∂(finite x.2).toMeasure, regular u := by
  filter_upwards [no_atoms A ha] with x hx
  exact ae_iff.mpr (ends_finite.measure_zero _)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
