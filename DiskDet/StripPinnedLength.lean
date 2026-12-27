import DiskDet.StripPinnedMoment
import DiskDet.RadialIdentification
import DiskDet.StripFixed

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

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

variable {a : ℝ}

def baseMass (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) :=
  gauge A a x * sizeOfChaos (scaledChaos ha.1 ha.2) x.2

theorem baseMass_meas (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (baseMass A ha) :=
  (gauge_meas A a).mul ((size_meas (scaled_meas ha.1 ha.2)).comp measurable_snd)

theorem base_moment :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2),
    2-a ≤ 1/128 → (∫⁻ x, baseMass A ha x ^ (3/4:ℝ) ∂freeSource) ≤ M := by
  obtain ⟨D,hD,h⟩ := Reserve.circle_fractional (by norm_num : (0:ℝ) < 7/8) le_rfl
  refine ⟨gaugeBound^(1/7:ℝ) * D^(6/7:ℝ),ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD),?_⟩
  intro A a ha hd
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hm := size_meas (scaled_meas ha.1 ha.2)
  refine (separate_moment freeSource (gauge_meas A a) (hm.comp hp.measurable)).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow (gauge_moment A ha.1 ha.2) (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  exact (hp.lintegral_comp (hm.pow_const (7/8:ℝ))).le.trans (h ha.1 ha.2 hd)

def pinned (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) : Measure UniformEmbedding.Boundary :=
  ((criticalScale a : ℝ≥0∞) * gauge A a x) • (lengthLimit ha x : Measure UniformEmbedding.Boundary)

theorem pinned_meas (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (pinned A ha) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  exact (measurable_const.mul (gauge_meas A a)).mul
    ((Measure.measurable_coe hs).comp (lengthLimit_meas ha))

theorem pinned_mass (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂freeSource, pinned A ha x univ =
      ENNReal.ofReal (lengthFactor a) * baseMass A ha x := by
  filter_upwards [radialCircle_eq_sub_limit ha] with x hx
  rw [pinned,lengthLimit,hx,Measure.smul_apply,smul_eq_mul]
  change _ * ((Semicircle.stretch a 0 : ℝ≥0∞) * (sub_limit ha.1 ha.2 x.2 : Measure UniformEmbedding.Boundary) univ) =
    _ * (gauge A a x * ((criticalScale a : ℝ≥0∞) *
      (sub_limit ha.1 ha.2 x.2 : Measure UniformEmbedding.Boundary) univ))
  have he : (Semicircle.stretch a 0 : ℝ≥0∞) = ENNReal.ofReal (lengthFactor a) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    simp [Semicircle.stretch]
  rw [he]
  ac_rfl

end Radius
end DiskDet.TripleAction.Strip
