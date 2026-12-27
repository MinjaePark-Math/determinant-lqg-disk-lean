import DiskDet.CenteredTranslation
import DiskDet.DiskAnomalyWeighting
import DiskDet.CrossRadial

/-! # Spectral weighting in the three-point chart with semicircle length -/
open Filter MeasureTheory Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.DirichletHeat Sobolev.Change ThreePoint
open ModeChange ModeChange.TranslationTail
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) (L : ℝ≥0)

theorem spectral_fixed {β p q : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw A (scaled (lengthEnsemble h) β L) n p q
    (∀ n, (P n).toMeasure = ((tiltedSource h).map (produce h A L p)).withDensity
      (perimeterWeight A spectralRatio n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (lengthEnsemble h).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk A (lengthEnsemble h) q β L)) := by
  obtain ⟨he,hm,ht⟩ := fixed_perimeter A spectral_anomaly (ensemble_harmonic h) β L hp hq
  refine ⟨fun n => ?_,hm,ht⟩
  rw [(produce_preserving h A L p).map_eq]
  exact he n

variable {a b : Charges} {ζ : ℂ} (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

def spectralPair (ζ : ℂ) (i : ℕ × ℕ) : Measure DiskPair :=
  let μ := (qDisk A (lengthEnsemble ha) a.q a.β L).toMeasure
  let D := density A spectralRatio ζ a b (radialRecord ha).toMeasure (radialRecord hb).toMeasure
    (power a.β) (power b.β) i
  μ.withDensity (DiskDet.Boundary.normalize μ (D ∘ centerField A))

variable (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
  (hrb : b.r = boundaryCharge b.β)
include hζ hra hrb

theorem spectral_center (i : ℕ × ℕ) :
    (spectralPair A L ha hb ζ i).map (centerField A) =
    (weightedPair A spectralRatio ζ L a b ha hb i).map (centerField A) := by
  have d := radial_admissible ha hra hζ
  have e := radial_admissible hb hrb hζ
  have hm : Measurable (density A spectralRatio ζ a b (radialRecord ha).toMeasure
      (radialRecord hb).toMeasure (power a.β) (power b.β) i) := by
    rw [density_eq A spectral_anomaly d e]
    exact (measurable_weight ζ a b (harmonicHead d i.2).measurable_correction
      (harmonicHead e i.2).measurable_correction).ennreal_ofReal.comp (measurable_extract _ _ _)
  have he := centered_tilt ha A a.q L hm
  rw [← same_ensemble ha] at he
  exact he

/-- Exact joint law of the retained projections and weak convergence of the
centered field at arbitrary relative rates of the two cutoffs. -/
theorem spectral_change :
    let P := spectralPair A L ha hb ζ
    let Q := qDisk A (lengthEnsemble hb) b.q b.β L
    (∀ i, IsProbabilityMeasure (P i) ∧
      (P i).map (cutoffPair A i ∘ centerField A) =
        Q.toMeasure.map (cutoffPair A i ∘ centerField A)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = (P i).map (centerField A)) ∧
      Tendsto laws atTop (𝓝 (Q.map (measurable_centerField A).aemeasurable)) := by
  obtain ⟨hi,laws,he,hl⟩ := pair_weighting A L ha hb spectral_anomaly hζ hra hrb
  have hw := spectral_center A L ha hb hζ hra hrb
  have ht := centered_ensemble hb A b.q L
  rw [← same_ensemble hb] at ht
  refine ⟨fun i => ?_,laws,fun i => (he i).trans (hw i).symm,?_⟩
  · have hmap : Measurable (cutoffPair A i) := by
      have hm : Measurable (sumPair (n := i.1) (k := 2*i.2) A) := by unfold sumPair; fun_prop
      exact hm.comp (measurable_extract _ _ _)
    constructor
    · constructor
      have h1 := congrArg (fun μ : Measure H0 => μ univ) (hw i)
      simp only [Measure.map_apply (measurable_centerField A) MeasurableSet.univ,preimage_univ] at h1
      exact h1.trans (hi i).1.measure_univ
    · rw [← Measure.map_map hmap (measurable_centerField A),
        ← Measure.map_map hmap (measurable_centerField A),hw i,ht,
        Measure.map_map hmap (measurable_centerField A),Measure.map_map hmap (measurable_centerField A)]
      exact (hi i).2
  · have hu : (qDisk A (lengthEnsemble hb) b.q b.β L).map (measurable_centerField A).aemeasurable =
        (qDisk A (ensemble hb) b.q b.β L).map (measurable_centerField A).aemeasurable :=
      ProbabilityMeasure.toMeasure_injective ht
    rw [hu]
    exact hl

/-- With the low-mode forecast and the target length convention, the
whole field and the perimeter converge jointly (Corollary 4.10). -/
theorem spectral_recovery :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (spectralPair A L ha hb ζ i).map
        (translateField b.β ∘ (Forecast.giveLength L ∘ Forecast.adjust A L hb i) ∘ centerField A)) ∧
      Tendsto laws atTop (𝓝 (qDisk A (lengthEnsemble hb) b.q b.β L)) := by
  have hc : Continuous (translateField b.β) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  obtain ⟨μ,he,ht⟩ := Forecast.cross_disk A L ha hb spectral_anomaly hζ hra hrb
  refine ⟨fun i => (μ i).map hc.measurable.aemeasurable,fun i => ?_,?_⟩
  · have hf := (Forecast.giveLength_cont L).measurable.comp (Forecast.adjust_meas A L hb i)
    rw [ProbabilityMeasure.toMeasure_map,he i,
      ← Function.comp_assoc (translateField b.β) (Forecast.giveLength L ∘ Forecast.adjust A L hb i) (centerField A),
      ← Measure.map_map (hc.measurable.comp hf) (measurable_centerField A),
      spectral_center A L ha hb hζ hra hrb,Measure.map_map (hc.measurable.comp hf)
        (measurable_centerField A),← Function.comp_assoc (Forecast.giveLength L) (Forecast.adjust A L hb i) (centerField A),
      Measure.map_map hc.measurable (hf.comp (measurable_centerField A))]
    rfl
  · have heq : qDisk A (lengthEnsemble hb) b.q b.β L =
        (qDisk A (ensemble hb) b.q b.β L).map hc.measurable.aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,disk_translation,same_ensemble]
    rw [heq]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hc

end DiskDet.Semicircle
