import DiskDet.SpectralThreePoint
import DiskDet.RetainedDisk

/-! # The retained boundary record in the semicircle convention -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.DirichletHeat Sobolev.Change ThreePoint Retained
open ModeChange ModeChange.TranslationTail
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) (L : ℝ≥0) {a b : Charges} {ζ : ℂ}
  (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

theorem observed_disk :
    (qDisk A (lengthEnsemble ha) a.q a.β L).toMeasure.map (observePair A) =
    (qDisk A (ensemble ha) a.q a.β L).toMeasure.map (observePair A) := by
  have he : observePair A ∘ translateField a.β = observePair A :=
    funext fun z => Prod.ext (congrFun (center_translate A a.β) z) rfl
  rw [disk_translation,← same_ensemble ha,Measure.map_map (observePair_meas A)
    (translate_meas a.β),he]

/-- The additive scalar and length are recovered together from the centered
field, using the semicircle convention also for the returned field. -/
theorem spectral_readout :
    ((qDisk A (lengthEnsemble ha) a.q a.β L).toMeasure.map (centerField A)).map
      (translateField a.β ∘ assemblePair ha A L) =
      (qDisk A (lengthEnsemble ha) a.q a.β L).toMeasure := by
  rw [centered_ensemble,← same_ensemble ha,centered_eq_target A L ha,
    ← Measure.map_map (translate_meas a.β) (assemblePair_meas ha A L),
    reconstruct_law A L ha,disk_translation,← same_ensemble ha]

variable (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
  (hrb : b.r = boundaryCharge b.β)
include hζ hra hrb

theorem observed_tilt (i : ℕ × ℕ) :
    (spectralPair A L ha hb ζ i).map (observePair A) =
    (weightedPair A spectralRatio ζ L a b ha hb i).map (observePair A) := by
  let D := density A spectralRatio ζ a b (radialRecord ha).toMeasure
    (radialRecord hb).toMeasure (power a.β) (power b.β) i
  have hm : Measurable D := by
    let d := radial_admissible ha hra hζ
    let e := radial_admissible hb hrb hζ
    unfold D
    rw [density_eq A spectral_anomaly d e]
    exact (measurable_weight ζ a b (harmonicHead d i.2).measurable_correction
      (harmonicHead e i.2).measurable_correction).ennreal_ofReal.comp (measurable_extract _ _ _)
  have H := map_normalized (qDisk A (lengthEnsemble ha) a.q a.β L).toMeasure
    (observePair_meas A) (hm.comp measurable_fst)
  rw [observed_disk A L ha] at H
  exact H.trans (map_normalized (qDisk A (ensemble ha) a.q a.β L).toMeasure
    (observePair_meas A) (hm.comp measurable_fst)).symm

/-- Proposition 4.11, with both boundary exponents strictly below two. The
singularity here applies to every weak subsequential limit. -/
theorem spectral_unmodified (hL : 0 < L) (hab : a.β ≠ b.β) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (spectralPair A L ha hb ζ i).map (observePair A)) ∧
      ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
        IsTightMeasureSet (range fun k => (laws (i k)).toMeasure) ∧
        (∃ μ : Ensemble, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => laws (i (s k))) atTop (𝓝 μ)) ∧
        (∀ μ : Ensemble, Tendsto (laws ∘ i) atTop (𝓝 μ) →
          μ.toMeasure.map Prod.fst =
            (qDisk A (lengthEnsemble hb) b.q b.β L).toMeasure.map (centerField A) ∧
          μ.toMeasure.MutuallySingular
            ((qDisk A (lengthEnsemble hb) b.q b.β L).toMeasure.map (observePair A))) := by
  obtain ⟨laws,he,ht⟩ := unmodified A L ha hb spectral_anomaly hζ hra hrb hL hab
  refine ⟨laws,fun i => (he i).trans (observed_tilt A L ha hb hζ hra hrb i).symm,?_⟩
  rw [observed_disk A L hb,centered_ensemble,← same_ensemble hb,centered_eq_target A L hb]
  exact ht

end DiskDet.Semicircle
