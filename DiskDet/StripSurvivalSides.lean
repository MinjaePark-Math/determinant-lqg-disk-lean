import DiskDet.StripMeanderLaw

/-! Time reversal and the absence of Gaussian ties identify the two survival probabilities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

theorem path_neq {t : ℝ} (ht : t ≠ 0) (c : ℝ) : ∀ᵐ ω ∂freeSource, path A ω t ≠ c := by
  have h := (path_law A t).map_eq
  haveI := noAtoms_gaussianReal (μ := 0) (v := 2 * |t|.toNNReal)
    (mul_pos (by norm_num) (Real.toNNReal_pos.mpr (abs_pos.mpr ht))).ne'
  have hz : (freeSource.map (fun ω => path A ω t)) {c} = 0 := by
    rw [h]
    exact measure_singleton _
  rw [Measure.map_apply (eval_meas A t) (measurableSet_singleton _)] at hz
  exact measure_eq_zero_iff_ae_notMem.mp hz

theorem minus_law (a : ℝ) : freeSource.map (minus ∘ origin A a) = process A a := by
  have hf : plus ∘ origin A a = (sink a ∘ plus) ∘ path A := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,plus,origin,height,sink,level,ContinuousMap.coe_mk,abs_abs]
  have hg : minus ∘ origin A a = (sink a ∘ plus) ∘ (reverse ∘ path A) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,minus,reverse,plus,origin,height,sink,level,
      ContinuousMap.coe_mk,abs_neg,abs_abs]
  have hm := (sink_meas a).comp plus_meas
  rw [process,hf,hg,← Measure.map_map hm (path_meas A),
    ← Measure.map_map hm (reverse_meas.comp (path_meas A)),← reversal_law A]

theorem strict_sides (a : ℝ) (n : ℕ) : past n =ᵐ[process A a] future n := by
  have hm : MeasurableSet {g | past n g = future n g} := by
    have he : {g | past n g = future n g} = (past n ∩ future n) ∪ ((past n)ᶜ ∩ (future n)ᶜ) := by
      ext g
      simp only [mem_setOf_eq,eq_iff_iff,mem_union,mem_inter_iff,mem_compl_iff]
      change (_ ∈ past n ↔ _ ∈ future n) ↔ _
      tauto
    rw [he]
    exact ((past_meas n).inter (future_meas n)).union
      ((past_meas n).compl.inter (future_meas n).compl)
  refine (ae_map_iff (plus_meas.comp (origin_meas A a)).aemeasurable hm).mpr ?_
  have h (j : ℤ) : ∀ᵐ ω ∂freeSource, 0 < j → height A a ω |tick n j| ≠ 0 := by
    by_cases hj : 0 < j
    · have hp : 0 < tick n j := (tick_zero n).symm.trans_lt (tick_strict n hj)
      filter_upwards [path_neq A (abs_pos.mpr hp.ne').ne' (drift a * abs |tick n j|)] with ω hω _
      exact sub_ne_zero.mpr hω
    exact Eventually.of_forall fun _ hj' => (hj hj').elim
  filter_upwards [path_zero A,ae_all_iff.mpr h] with ω h₀ hω
  apply propext
  change (∀ j : ℤ, j < 0 → height A a ω |tick n j| < 0) ↔
    (∀ j : ℤ, 0 ≤ j → height A a ω |tick n j| ≤ 0)
  constructor
  · intro k j hj
    rcases hj.eq_or_lt with rfl | h'
    · simp [height,tick_zero,h₀]
    simpa only [tick_neg,abs_neg] using (k (-j) (by omega)).le
  intro k j hj
  simpa only [tick_neg,abs_neg] using (k (-j) (by omega)).lt_of_ne (hω (-j) (by omega))

theorem past_eq (a : ℝ) (n : ℕ) :
    leftTest A a n (fun _ => 1) = survival A a n := by
  rw [leftTest,minus_law,lintegral_indicator (past_meas n),setLIntegral_one]
  exact measure_congr (strict_sides A a n)

end Contest
end DiskDet.DiameterGreen.Grid
