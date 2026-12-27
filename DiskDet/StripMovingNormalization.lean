import DiskDet.StripMovingBalance

/-! Normalization of the third mark and its geometry factor. -/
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

def insertionMass (ha : a ∈ Ioo (0:ℝ) 2) :=
  fee a (scale a) * Palm.moment ha.1 ha.2

theorem insertion_good : 0 < insertionMass ha ∧ insertionMass ha ≠ ∞ := by
  have h := fee_good a (scale_good ha.2).1 (scale_good ha.2).2
  exact ⟨positive_product h.1 (Palm.moment_positive ha.1 ha.2),
    ENNReal.mul_ne_top h.2 ENNReal.ofReal_ne_top⟩

theorem target_one : TargetMean ha (scale a) (testBulk A a (fun _ => 1)) (insertionMass ha) := by
  haveI := sub_tilt_probability ha.1 ha.2
  apply ae_of_all
  intro u
  have h := target_band ha (ordered left right u) (scale_good ha.2).1 (scale_good ha.2).2
    (measurable_const (a := (1:ℝ≥0∞)))
  simpa only [insertionMass,testBulk,lintegral_const,measure_univ,mul_one] using h

theorem balance_one :
    Palm.factor a left right * (peakMass A ha * average A ha (fun _ => 1)) =
      geometry * (scale a * (Palm.coefficient a * insertionMass ha)) :=
  balance A ha measurable_const (ae_of_all _ fun _ _ _ => rfl) (target_one A ha)

theorem average_one : average A ha (fun _ => 1) =
    ∫⁻ x, ENNReal.ofReal (Strip.weight a x) ∂(records (assembled A a (low ha))).toMeasure := by
  rw [records,ProbabilityMeasure.toMeasure_map,
    lintegral_map (show Measurable (fun x => ENNReal.ofReal (Strip.weight a x)) from
      (Strip.weight_meas a).ennreal_ofReal) record_meas]
  simp only [average,mul_one]

theorem geometry_finite (A : SmoothBasis) : geometry ≠ ∞ := by
  let b : ℝ := 2-1/128
  have hb : b ∈ Ico (2-1/128:ℝ) 2 := ⟨le_rfl,by unfold b; norm_num⟩
  have hv := assembled_valid A hb
  have he := balance_one A (interior hb)
  rw [average_one,hv.mass] at he
  have hp := mul_ne_zero (scale_good hb.2).1.ne'
    (mul_ne_zero (Palm.coefficient_pos b).ne' (insertion_good (interior hb)).1.ne')
  intro h
  rw [h,ENNReal.top_mul hp] at he
  exact ENNReal.mul_ne_top (Palm.factor_finite b left right)
    (ENNReal.mul_ne_top (peakMass_finite_all A (interior hb)) ENNReal.ofReal_ne_top) he

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
