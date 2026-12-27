import DiskDet.StripSampling
import DiskDet.Loops

/-! Extension to nonnegative integrals by truncation. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Sampling
open TripleAction.Strip.Radius CriticalLength
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def trunc (F : S × T → ℝ≥0∞) (n : ℕ) (p : S × T) := (min (F p) (n:ℝ≥0∞)).toReal

theorem trunc_meas {F : S × T → ℝ≥0∞} (hf : Measurable F) (n : ℕ) :
    Measurable (trunc F n) := (hf.min measurable_const).ennreal_toReal

theorem trunc_int {F : S × T → ℝ≥0∞} (hf : Measurable F) (n : ℕ) (x : S) :
    Integrable (fun t => trunc F n (x,t)) Q := by
  refine (integrable_const (n:ℝ)).mono'
    ((trunc_meas hf n).comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards with t
  rw [trunc,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
    (min_le_right (F (x,t)) (n:ℝ≥0∞))

theorem trunc_limit {F : S × T → ℝ≥0∞} (hf : Measurable F) (x : S) :
    Tendsto (fun n => ENNReal.ofReal (value Q (trunc F n) x)) atTop
      (𝓝 (∫⁻ t, F (x,t) ∂Q)) := by
  let f := fun (n : ℕ) (t : T) => min (F (x,t)) (n:ℝ≥0∞)
  have he (n : ℕ) : ENNReal.ofReal (value Q (trunc F n) x) = ∫⁻ t, f n t ∂Q := by
    rw [value,ofReal_integral_eq_lintegral_ofReal (trunc_int hf _ _)
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun t => ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))
  have hs (t : T) : F (x,t) = ⨆ n, f n t := by
    unfold f
    by_cases hz : F (x,t) = ∞
    · simp [hz,ENNReal.iSup_natCast]
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hz
    exact le_antisymm (le_iSup_of_le n (le_min le_rfl hn.le)) (iSup_le fun _ => min_le_left _ _)
  have hm : Monotone f := fun _ _ h _ => min_le_min_left _ (by exact_mod_cast h)
  simp_rw [he,hs]
  rw [lintegral_iSup (fun n => (show Measurable (fun t => F (x,t)) from
    hf.comp measurable_prodMk_left).min measurable_const) hm]
  exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono (hm h))

end DiskDet.DiameterGreen.Sampling
