import DiskDet.FamilyRecovery
import DiskDet.GeneralForecast

/-! # Length records when either disk is critical

For the target we use the readouts obtained from the marked uniform law.
They are measurable functions of the harmonic coefficients alone. This
lets us distinguish the limit with a reconstructed length from all possible
limits that keep the original boundary measure.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change ThreePoint ModeChange ModeChange.TranslationTail
open TripleAction.Palm.MarkLimit.Block Forecast Retained
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
  (hb : b ∈ Ioc (0:ℝ) 2) (hp : 0 < p) (hq : 0 < q) (L K : ℝ≥0)

/-- Corollary 4.10 for the whole family, including either endpoint.
The readout is chosen once for the target and works for every source.
The scalar translation precedes the conditional arctangent expectation. -/
theorem joint_recovery (hK : 0 < K) :
    ∃ (C : (ℕ → ℝ) → ℝ) (R : (ℕ → ℝ) → ProbabilityMeasure Boundary)
      (_ : Measurable C) (hr : Measurable R),
      ((sampleLaw q (familyModes A hb).toMeasure).map
        (fun z => (centeredSample A z + C z.2.1 • oneImage, R z.2.1))).map (giveLength K) =
          (diskPairLaw A hb q K).toMeasure ∧
      ∀ {a p : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (hp : 0 < p) (L : ℝ≥0),
        ∃ laws : ℕ × ℕ → Ensemble,
          (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map
            (giveLength K ∘ familyPredict A hb (shiftScalar b C) hr i ∘ diskRead A)) ∧
          Tendsto laws atTop (𝓝 (qDisk A (adjustedFamily A hb) q b K)) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨C,R,hC,hR,he⟩ := family_mode_readout A hb hk
  have hid := restore_family A hb hq K hC hR he
  refine ⟨C,R,hC,hR,hid,?_⟩
  intro a p ha hp L
  exact family_forecast_exact A ha hb hp hq L K hC hR hid

/-- Proposition 4.11. Tightness and the target field marginal persist,
but every subsequential limit is singular to the target joint law when
the two boundary exponents differ. -/
theorem original_length_limits (hL : 0 < L) (hne : a ≠ b) :
    let Q := qDisk A (adjustedFamily A hb) q b L
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map (observePair A)) ∧
      ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
        IsTightMeasureSet (range fun k => (laws (i k)).toMeasure) ∧
        (∃ μ : Ensemble, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => laws (i (s k))) atTop (𝓝 μ)) ∧
        (∀ μ : Ensemble, Tendsto (laws ∘ i) atTop (𝓝 μ) →
          μ.toMeasure.map Prod.fst = Q.toMeasure.map (centerField A) ∧
          μ.toMeasure.MutuallySingular (Q.toMeasure.map (observePair A))) := by
  obtain ⟨_,R,_,hR,he⟩ := family_mode_readout A hb (show (0:ℝ) < L by exact_mod_cast hL)
  have hr := centered_read_length A hb hq hR (he.mono fun _ hz => hz.1)
  obtain ⟨laws,heq,ht⟩ := adjusted_limits A ha hb hp hq L hL hne
  refine ⟨laws,heq,fun i hi => ?_⟩
  obtain ⟨htight,hsub,hlim⟩ := ht i hi
  refine ⟨htight,hsub,fun μ hμ => ?_⟩
  obtain ⟨hf,hs⟩ := hlim μ hμ
  exact ⟨hf,hs _ (hR.comp (Subcritical.Raw.measurable_read A)) hr⟩

end DiskDet.Semicircle
