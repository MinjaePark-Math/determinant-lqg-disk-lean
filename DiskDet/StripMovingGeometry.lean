import DiskDet.StripMovingScore

/-! Separation of the strip-time window from the normalized disk test. -/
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

def arcFactor (u : U) :=
  Palm.volumeFactor (ordered left right u) * arc.indicator (fun _ => (1:ℝ≥0∞)) u

def geometry := ∫⁻ u, arcFactor u ∂mCircle

theorem arcFactor_meas : Measurable arcFactor := by
  have hm : Measurable (ordered left right) :=
    (cyclic_meas target).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact (Palm.volume_meas.comp hm).mul (measurable_const.indicator arc_meas)

theorem ends_ne : left ≠ right := fun h => by
  have : (-1:ℂ) = 1 := congrArg Subtype.val h
  norm_num at this

def twoRecord (x : V) := twice a left right (Palm.record ha.1 ha.2 x)

theorem twoRecord_meas : Measurable (twoRecord ha) :=
  (twice_meas a left right).comp (Palm.record_meas ha.1 ha.2)

theorem twoRecord_finite : ∀ᵐ x ∂Pstd, IsFiniteMeasure (twoRecord ha x).2 := by
  filter_upwards [double_mass ha ends_ne] with x hx
  rw [twoRecord,twice_measure]
  exact ⟨hx.2⟩

def TargetMean (k : ℝ≥0∞) (G : Record → ℝ≥0∞) (r : ℝ≥0∞) : Prop :=
  ∀ᵐ u ∂mCircle, (∫⁻ p, band a (Palm.charge a)
    (k * (mappedRecord ha (ordered left right u) p).2 univ) *
    G (mappedRecord ha (ordered left right u) p) ∂Palm.source (Palm.charge a)) = r

theorem separate {k r : ℝ≥0∞} {G : Record → ℝ≥0∞} (hg : Measurable G)
    (hr : TargetMean ha k G r) :
    Palm.factor a left right * (∫⁻ x, markedSum a k G (twoRecord ha x) ∂Pstd) =
    geometry * (Palm.coefficient a * r) := by
  refine (marked_law ha ends_ne (markedTest_meas a k hg)).trans ?_
  rw [geometry,← lintegral_mul_const _ arcFactor_meas]
  apply lintegral_congr_ae
  filter_upwards [hr] with u hu
  have hc : arc.indicator (fun _ => (1:ℝ≥0∞)) u ≠ ∞ := by
    by_cases h : u ∈ arc <;> simp [h]
  simp only [markedTest,arcFactor]
  rw [lintegral_const_mul' _ _ hc,hu]
  ac_rfl

def paired (p : V × ℝ) := Palm.move a p.2 (twoRecord ha p.1)

theorem paired_meas : Measurable (paired ha) :=
  (Palm.move_meas a).comp (((twoRecord_meas ha).comp measurable_fst).prodMk measurable_snd)

theorem evaluate_score {k r : ℝ≥0∞} (ht : k ≠ ∞) {G : Record → ℝ≥0∞}
    (hg : Measurable G) (hr : TargetMean ha k G r) :
    Palm.factor a left right * (∫⁻ p, scoreRecord a k G (paired ha p) ∂Palm.source (drift a)) =
      geometry * (k * (Palm.coefficient a * r)) := by
  have hm : Measurable (fun p => scoreRecord a k G (paired ha p)) :=
    (score_meas a k hg).comp (paired_meas ha)
  rw [Palm.source,lintegral_prod _ hm.aemeasurable,mul_left_comm geometry,
    ← separate ha hg hr,mul_left_comm k,← lintegral_const_mul' _ _ ht]
  apply congrArg (Palm.factor a left right * ·)
  apply lintegral_congr_ae
  filter_upwards [twoRecord_finite ha] with x hx
  exact score_integral a ht hg (twoRecord ha x)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
