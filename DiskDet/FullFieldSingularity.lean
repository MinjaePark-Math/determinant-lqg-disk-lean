import DiskDet.LiouvilleField

/-!
# Mutual singularity of the observed laws (Remark after Theorem 1.3)

Singularity can be lost under pushforward. Here the same Borel decoder
recovers both infinite sequences at all positive charges, so a separating
event for either Gaussian sequence gives a separating event for the fields.
-/

open Filter MeasureTheory
namespace DiskDet.TwoCharge
open SequenceLaw
noncomputable section

private theorem singular_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f : X → Y} (hf : Measurable f)
    (hs : (μ.map f).MutuallySingular (ν.map f)) : μ.MutuallySingular ν := by
  refine ⟨f ⁻¹' hs.nullSet, hf hs.measurableSet_nullSet,
    Measure.preimage_null_of_map_null hf.aemeasurable hs.measure_nullSet, ?_⟩
  exact Measure.preimage_null_of_map_null hf.aemeasurable hs.measure_compl_nullSet

/-- Changing either positive charge separates the infinite coordinate laws. -/
theorem reference_mutuallySingular {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) (hne : p ≠ q ∨ b ≠ d) :
    (reference p b).MutuallySingular (reference q d) := by
  unfold reference
  rcases hne with h | h
  · have hs := Singularity.source_mutuallySingular hp hq h
    refine ⟨(Prod.fst ∘ Prod.fst) ⁻¹' hs.nullSet,
      (measurable_fst.comp measurable_fst) hs.measurableSet_nullSet, ?_, ?_⟩
    · exact Measure.quasiMeasurePreserving_fst.preimage_null
        (Measure.quasiMeasurePreserving_fst.preimage_null hs.measure_nullSet)
    · exact Measure.quasiMeasurePreserving_fst.preimage_null
        (Measure.quasiMeasurePreserving_fst.preimage_null hs.measure_compl_nullSet)
  · have hs := Singularity.source_mutuallySingular hb hd h
    refine ⟨(Prod.snd ∘ Prod.fst) ⁻¹' hs.nullSet,
      (measurable_snd.comp measurable_fst) hs.measurableSet_nullSet, ?_, ?_⟩
    · exact Measure.quasiMeasurePreserving_fst.preimage_null
        (Measure.quasiMeasurePreserving_snd.preimage_null hs.measure_nullSet)
    · exact Measure.quasiMeasurePreserving_fst.preimage_null
        (Measure.quasiMeasurePreserving_snd.preimage_null hs.measure_compl_nullSet)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {v w : ℕ → E} {c : E}

/-- The observed field law is σ-finite, using the recovered coordinates. -/
theorem sigmaFinite_liouville (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    SigmaFinite (liouville v w c p b) := by
  apply SigmaFinite.of_map _ (measurable_decode P).aemeasurable
  rw [decode_law P hv hw hp hb]
  unfold reference constantLaw
  infer_instance

/-- Distinct charges give mutually singular measures even when only the Weyl
field is retained. -/
theorem observed_mutuallySingular (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) (hne : p ≠ q ∨ b ≠ d) :
    (liouville v w c p b).MutuallySingular
      (liouville v w c q d) := by
  apply singular_pullback (measurable_decode P)
  rw [decode_law P hv hw hp hb, decode_law P hv hw hq hd]
  exact reference_mutuallySingular hp hq hb hd hne

/-- This persists after every finite determinant tilt, even though the integrals
of bounded continuous tests of bounded support tend to the target integrals. -/
theorem cutoff_mutuallySingular (P : Probes v w c) (hv : Summable fun j => ‖v j‖^2)
    (hw : Summable fun j => ‖w j‖^2) {p q b d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hd : 0 < d) (hne : p ≠ q ∨ b ≠ d) (N M : ℕ) :
    (weighted P N M p q b d).MutuallySingular
      (liouville v w c q d) := by
  exact (observed_mutuallySingular P hv hw hp hq hb hd hne).mono_ac
    (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

end
end DiskDet.TwoCharge
