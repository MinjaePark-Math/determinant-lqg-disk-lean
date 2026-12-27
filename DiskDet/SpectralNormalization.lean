import DiskDet.SpectralFamily
import DiskDet.CenteredTranslation

/-! # Changing the raw length convention up to and including the endpoint

The semicircle normalization multiplies raw lengths by a deterministic
factor. For a prescribed perimeter this translates the Weyl field. The
translation intertwines the *normalized spectral tilts* as measures on
pairs, even when the source or target is critical.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.DirichletHeat Sobolev.Change ThreePoint
open TripleAction.Palm.MarkLimit.Block
open ModeChange.TranslationTail
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (hb : b ∈ Ioc (0:ℝ) 2)

def adjustedFamily := (globalFamily A ha).map (adjust_meas a).aemeasurable

theorem adjusted_subcritical (hs : a < 2) :
    adjustedFamily A ha = lengthEnsemble (show a ∈ Ioo (0:ℝ) 2 from ⟨ha.1,hs⟩) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [adjustedFamily,semicircle_ensemble,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,global_sub A ha hs]

theorem adjusted_harmonic :
    ∀ᵐ z ∂(adjustedFamily A ha).toMeasure, WeakHarmonic z.1 := by
  rw [adjustedFamily,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (p := fun z : DiskPair => WeakHarmonic z.1) (adjust_meas a).aemeasurable
    (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [global_harmonic A ha] with z hz
  change WeakHarmonic (z.1 - (2/a * Real.log (lengthFactor a)) • oneImage)
  rw [sub_eq_add_neg,← neg_smul]
  exact hz.add (weakHarmonic_one.smul _)

theorem adjusted_disk (p : ℝ) (L : ℝ≥0) :
    (qDisk A (adjustedFamily A ha) p a L).toMeasure =
      (diskPairLaw A ha p L).toMeasure.map (translateField a) := by
  let μ := (globalFamily A ha).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  have hf := (background_continuous a L).measurable.comp (adjust_meas a)
  have h := Measure.map_prod_map μ G hf measurable_id
  have k := Measure.map_prod_map μ G (background_continuous a L).measurable measurable_id
  rw [Measure.map_id] at h k
  simp only [adjustedFamily,diskPairLaw,qDisk,jointLaw,scaled,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (background_continuous a L).measurable (adjust_meas a),h,k,
    Measure.map_map (continuous_addGaussian p).measurable (hf.prodMap measurable_id),
    Measure.map_map (continuous_addGaussian p).measurable
      ((background_continuous a L).measurable.prodMap measurable_id),
    Measure.map_map (translate_meas a) ((continuous_addGaussian p).measurable.comp
      ((background_continuous a L).measurable.prodMap measurable_id))]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,Prod.map,background,adjust,addGaussian,translateField,
    id_eq,smul_add,smul_sub]
  abel_nf

theorem adjusted_fixed (L : ℝ≥0) (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw A (scaled (adjustedFamily A ha) a L) n p q
    (∀ n, (P n).toMeasure = (qDisk A (adjustedFamily A ha) p a L).toMeasure.withDensity
      (perimeterWeight A spectralRatio n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (adjustedFamily A ha).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk A (adjustedFamily A ha) q a L)) :=
  fixed_perimeter A spectral_anomaly (adjusted_harmonic A ha) a L hp hq

variable (hp : 0 < p) (hq : 0 < q)

def adjustedTilt (L : ℝ≥0) (i : ℕ × ℕ) :=
  let μ := (qDisk A (adjustedFamily A ha) p a L).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (spectralWeight A ha hb hp hq i))

theorem adjusted_tilt_eq (L : ℝ≥0) (i : ℕ × ℕ) :
    adjustedTilt A ha hb hp hq L i =
      (spectralTilt A ha hb hp hq L i).map (translateField a) := by
  have hm : Measurable (spectralWeight A ha hb hp hq i) := by
    rw [spectralWeight_eq]
    exact diskWeight_meas A ha hb hp hq i
  have hinv : spectralWeight A ha hb hp hq i ∘ translateField a = spectralWeight A ha hb hp hq i := by
    rw [spectralWeight_eq,TripleAction.Palm.MarkLimit.Block.diskWeight,Function.comp_assoc,
      show diskRead A ∘ translateField a = diskRead A from center_translate A a]
  have h := map_normalized (diskPairLaw A ha p L).toMeasure (translate_meas a) hm
  rw [hinv,← adjusted_disk] at h
  exact h.symm

theorem adjusted_change (L K : ℝ≥0) :
    let Q := qDisk A (adjustedFamily A hb) q b K
    (∀ i, IsProbabilityMeasure (adjustedTilt A ha hb hp hq L i) ∧
      (adjustedTilt A ha hb hp hq L i).map (diskHeads A i) =
        Q.toMeasure.map (diskHeads A i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map (diskRead A)) ∧
      Tendsto laws atTop (𝓝 (Q.map (diskRead_meas A).aemeasurable)) := by
  have hi (c : ℝ) : diskRead A ∘ translateField c = diskRead A := center_translate A c
  have he (c : ℝ) (i : ℕ × ℕ) : diskHeads A i ∘ translateField c = diskHeads A i := by
    rw [diskHeads,Function.comp_assoc,hi]
  obtain ⟨h,laws,hm,ht⟩ := spectral_passage A ha hb hp hq L K
  refine ⟨fun i => ?_,laws,fun i => ?_,?_⟩
  · rw [adjusted_tilt_eq,adjusted_disk]
    haveI := (h i).1
    have hf : Measurable (diskHeads A i) := (cutoffPair_meas A i).comp (diskRead_meas A)
    rw [Measure.map_map hf (translate_meas a),Measure.map_map hf (translate_meas b),he,he]
    exact ⟨Measure.isProbabilityMeasure_map (translate_meas a).aemeasurable,(h i).2⟩
  · rw [adjusted_tilt_eq,Measure.map_map (diskRead_meas A) (translate_meas a),hi]
    exact hm i
  · have hu : (qDisk A (adjustedFamily A hb) q b K).map (diskRead_meas A).aemeasurable =
        (diskPairLaw A hb q K).map (diskRead_meas A).aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,adjusted_disk,
        Measure.map_map (diskRead_meas A) (translate_meas b),hi]
    exact hu.symm ▸ ht

end DiskDet.Semicircle
