import DiskDet.SemicircleFieldBias

/-! # The three-point insertion on the perimeter-biased free field
Here both components of the splitting are functions of the shifted field.
The independent factor includes the entire normalized boundary measure. -/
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

open ModeChange.Subcritical HarmonicMass UniformEmbedding
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)

def insertedField (h : H0) : H0 :=
  h + a • logField - (2 / a * log (fieldRaw ha B h univ).toReal) • oneImage

def insertedLength (h : H0) : Measure Boundary := unit (fieldRaw ha B h)

def insertedHarmonic (h : H0) : H0 := extractHarmonic B.e (insertedField ha B h)

def insertedBulk (h : H0) : H0 := insertedField ha B h - insertedHarmonic ha B h

theorem insertedField_meas : Measurable (insertedField ha B) :=
  (measurable_id.add measurable_const).sub ((measurable_const.mul
    ((Measure.measurable_coe MeasurableSet.univ).comp (fieldRaw_meas ha B)).ennreal_toReal.log).smul
      measurable_const)

theorem insertedLength_meas : Measurable (insertedLength ha B) :=
  unit_meas.comp (fieldRaw_meas ha B)

theorem insertedHarmonic_meas : Measurable (insertedHarmonic ha B) :=
  (measurable_extractHarmonic B.e).comp (insertedField_meas ha B)

theorem insertedBulk_meas : Measurable (insertedBulk ha B) :=
  (insertedField_meas ha B).sub (insertedHarmonic_meas ha B)

theorem inserted_exact :
    ∀ᵐ ω ∂tiltedSource ha, let h := freeBulk B ω + freeHarmonic ω
      insertedField ha B h = freeBulk B ω + (markedPair ha ω).1 ∧
      insertedLength ha B h = unit (marked ha ω) ∧
      insertedHarmonic ha B h = (markedPair ha ω).1 ∧
      insertedBulk ha B h = freeBulk B ω := by
  have hr := (projection_recovery B.e B.ortho 1 (tilted_bulk ha B)
    (H := fun ω => (markedPair ha ω).1) (markedPair_harmonic ha)).2.2.2.2
  filter_upwards [hr,marked_field ha B,(tilt_ac ha).ae_le (fieldRaw_on_sample ha B)]
    with ω h k he
  rw [one_smul] at h
  have hf : insertedField ha B (freeBulk B ω + freeHarmonic ω) =
      freeBulk B ω + (markedPair ha ω).1 := by
    rw [insertedField,he]
    exact k.1.symm
  dsimp only
  rw [insertedBulk,insertedHarmonic,insertedLength,hf,he,h,add_sub_cancel_right]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem inserted_bulk_law : MeasurePreserving (insertedBulk ha B) (biasedLaw ha B)
    (gaussianLaw B.e).toMeasure := by
  have hp := field_bias_law ha B
  refine ⟨insertedBulk_meas ha B,?_⟩
  rw [← hp.map_eq,Measure.map_map (insertedBulk_meas ha B) hp.measurable,
    ← (tilted_bulk ha B).map_eq]
  exact Measure.map_congr ((inserted_exact ha B).mono fun _ h => h.2.2.2)

theorem inserted_harmonic_ae :
    ∀ᵐ h ∂biasedLaw ha B, WeakHarmonic (insertedHarmonic ha B h) := by
  have hp := field_bias_law ha B
  rw [← hp.map_eq]
  apply (ae_map_iff hp.aemeasurable
    ((insertedHarmonic_meas ha B) isClosed_weakHarmonic.measurableSet)).mpr
  filter_upwards [inserted_exact ha B,markedPair_harmonic ha] with ω h k
  exact h.2.2.1.symm ▸ k

theorem inserted_independent :
    IndepFun (insertedBulk ha B) (fun h => (insertedHarmonic ha B h,insertedLength ha B h))
      (biasedLaw ha B) := by
  letI := biased_probability ha B
  letI := tiltedSource_probability ha
  have hp := field_bias_law ha B
  have h₁ := insertedBulk_meas ha B
  have h₂ := (insertedHarmonic_meas ha B).prodMk (insertedLength_meas ha B)
  rw [indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable,
    ← hp.map_eq,Measure.map_map (h₁.prodMk h₂) hp.measurable,Measure.map_map h₁ hp.measurable,
    Measure.map_map h₂ hp.measurable]
  apply (indepFun_iff_map_prod_eq_prod_map_map (h₁.comp hp.measurable).aemeasurable
    (h₂.comp hp.measurable).aemeasurable).mp
  let f := fun x : ℕ → ℝ => ((adjust a (ThreePoint.sample ha x)).1,
    unit (marked ha (0,x)))
  have hf : Measurable f := ((adjust_meas a).comp (ThreePoint.sample_meas ha)).fst.prodMk
    (unit_meas.comp ((marked_meas ha).comp (measurable_const.prodMk measurable_id)))
  have hi : IndepFun (freeBulk B) (fun ω => f ω.2) (tiltedSource ha) := by
    rw [tiltedSource_product]
    exact indepFun_prod (Readout.measurable_field id (bulk B.e)) hf
  refine hi.congr ((inserted_exact ha B).mono fun _ h => h.2.2.2.symm) ?_
  filter_upwards [inserted_exact ha B] with ω h
  exact Prod.ext h.2.2.1.symm h.2.1.symm

theorem inserted_projections :
    ∀ᵐ h ∂biasedLaw ha B, insertedField ha B h = insertedBulk ha B h + insertedHarmonic ha B h ∧
      Tendsto (fun n => projection B.e n (insertedField ha B h)) atTop
        (𝓝 (insertedBulk ha B h)) := by
  have hp := (projection_recovery B.e B.ortho 1 (inserted_bulk_law ha B)
    (inserted_harmonic_ae ha B)).1
  filter_upwards [hp] with h hh
  have he : insertedField ha B h = insertedBulk ha B h + insertedHarmonic ha B h :=
    (sub_add_cancel _ _).symm
  simp only [one_smul,← he] at hh
  exact ⟨he,hh⟩


end DiskDet.Semicircle
end
