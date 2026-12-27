import DiskDet.SemicircleSubcriticalIdentity
import DiskDet.SemicircleEnsemble
import DiskDet.ThreePointWeight

/-! # Perimeter bias on the centered free field itself
The boundary measure in the density is evaluated on a Sobolev distribution.
The coupling and the semicircle scheme identify it with the raw mass of
the three boundary insertions. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart Sobolev.Change Barrier DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

open ModeChange.Subcritical HarmonicMass
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)


def fieldLength (h : H0) := fromHarmonic B ha (extractHarmonic B.e h)

def fieldRaw (h : H0) := Insert.rawLength a (fieldLength ha B h)

def fieldPower (h : H0) := ((fieldRaw ha B h univ).toReal) ^ (4/a^2 - 2 : ℝ)

def biasedLaw : Measure H0 :=
  (centeredLaw B 1 1).toMeasure.withDensity (DiskDet.Boundary.normalize (centeredLaw B 1 1).toMeasure (fun h => ENNReal.ofReal (fieldPower ha B h)))

theorem fieldRaw_meas : Measurable (fieldRaw ha B) :=
  (Insert.raw_meas a).comp ((fromHarmonic_meas B ha).comp (measurable_extractHarmonic B.e))

theorem fieldPower_meas : Measurable (fieldPower ha B) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (fieldRaw_meas ha B)).ennreal_toReal.pow_const _

theorem fieldLength_on_sample :
    ∀ᵐ ω ∂freeSource, fieldLength ha B (freeBulk B ω + freeHarmonic ω) = lengthLimit ha ω := by
  filter_upwards [free_recovered B,length_from_harmonic B ha] with ω h he
  rw [fieldLength,h.1,he]

theorem fieldRaw_on_sample :
    ∀ᵐ ω ∂freeSource, fieldRaw ha B (freeBulk B ω + freeHarmonic ω) = marked ha ω := by
  filter_upwards [fieldLength_on_sample ha B] with ω h
  rw [fieldRaw,h,marked]

theorem fieldPower_on_sample :
    (fieldPower ha B ∘ (fun ω => freeBulk B ω + freeHarmonic ω)) =ᵐ[freeSource] powerMass ha := by
  filter_upwards [fieldRaw_on_sample ha B] with ω h
  rw [Function.comp_apply,fieldPower,h]
  rfl

theorem field_perimeter :
    ∀ᵐ h ∂(centeredLaw B 1 1).toMeasure, 0 < fieldRaw ha B h univ ∧ fieldRaw ha B h univ < ⊤ := by
  have hm := (Measure.measurable_coe MeasurableSet.univ).comp (fieldRaw_meas ha B)
  rw [← (sum_centeredLaw B).map_eq]
  apply (ae_map_iff (sum_centeredLaw B).aemeasurable
    ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const))).mpr
  filter_upwards [fieldRaw_on_sample ha B,perimeter_bounds ha] with ω h hp
  change 0 < fieldRaw ha B (freeBulk B ω + freeHarmonic ω) univ ∧
    fieldRaw ha B (freeBulk B ω + freeHarmonic ω) univ < ⊤
  rw [h]
  exact hp

theorem field_moment :
    Integrable (fieldPower ha B) (centeredLaw B 1 1).toMeasure ∧ 0 < ∫ h, fieldPower ha B h ∂(centeredLaw B 1 1).toMeasure := by
  have hm := (fieldPower_meas ha B).aestronglyMeasurable (μ := (centeredLaw B 1 1).toMeasure)
  refine ⟨((sum_centeredLaw B).integrable_comp hm).mp
    ((powerMass_integrable ha).congr (fieldPower_on_sample ha B).symm),?_⟩
  rw [← (sum_centeredLaw B).map_eq,integral_map (sum_centeredLaw B).aemeasurable
    (fieldPower_meas ha B).aestronglyMeasurable]
  exact (powerMass_mean ha).trans_eq (integral_congr_ae (fieldPower_on_sample ha B).symm)

theorem field_bias_law :
    MeasurePreserving (fun ω => freeBulk B ω + freeHarmonic ω) (tiltedSource ha)
      (biasedLaw ha B) := by
  have hp := sum_centeredLaw B
  let g := fun h => ENNReal.ofReal (fieldPower ha B h)
  have he : (fun ω => ENNReal.ofReal (powerMass ha ω)) =ᵐ[freeSource]
      g ∘ (fun ω => freeBulk B ω + freeHarmonic ω) :=
    (fieldPower_on_sample ha B).mono fun _ h => congrArg ENNReal.ofReal h.symm
  refine ⟨hp.measurable,?_⟩
  rw [biasedLaw,← hp.map_eq,← ThreePoint.map_normalized freeSource hp.measurable
    (fieldPower_meas ha B).ennreal_ofReal]
  apply congrArg (Measure.map _)
  apply withDensity_congr_ae
  filter_upwards [he] with ω h
  unfold DiskDet.Boundary.normalize
  exact congrArg₂ (· / ·) h (lintegral_congr_ae he)

theorem biased_probability : IsProbabilityMeasure (biasedLaw ha B) := by
  letI := tiltedSource_probability ha
  rw [← (field_bias_law ha B).map_eq]
  exact Measure.isProbabilityMeasure_map (field_bias_law ha B).aemeasurable

theorem tilt_ac : tiltedSource ha ≪ freeSource := withDensity_absolutelyContinuous _ _

theorem biased_length_limit {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) :
    CriticalLength.InProbability (tiltedSource ha) (fun n => arcLength B a (v n))
      (fun ω => fieldLength ha B (freeBulk B ω + freeHarmonic ω)) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := subcritical_arcLength_weak B ha hv ht u hu
  refine ⟨s,hs,(tilt_ac ha).ae_le ?_⟩
  filter_upwards [h,fieldLength_on_sample ha B] with ω hω he
  rw [he]
  exact hω


end DiskDet.Semicircle
end
