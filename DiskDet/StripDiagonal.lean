import DiskDet.StripBands
import DiskDet.CriticalLength

/-! Selecting an expanding compact window along a subsequence. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open CriticalLength
namespace Radius
variable {W X : Type*} [MeasurableSpace W] {P : Measure W}

theorem diagonal [PseudoMetricSpace X] [IsFiniteMeasure P]
    {f : ℕ → ℕ → W → X} {g : ℕ → W → X} {y : W → X}
    (hm : ∀ k n, AEStronglyMeasurable (f k n) P)
    (hf : ∀ k, InProbability P (f k) (g k))
    (hg : ∀ᵐ w ∂P, Tendsto (fun k => g k w) atTop (𝓝 (y w)))
    (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ r v : ℕ → ℕ, StrictMono r ∧ StrictMono v ∧ ∀ᵐ w ∂P,
      Tendsto (fun i => f (r i) (u (v i)) w) atTop (𝓝 (y w)) := by
  let ε := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (i : ℕ) : ∀ᶠ j in atTop,
      P {x | ε i ≤ dist (f i (u j) x) (g i x)} ≤ ENNReal.ofReal (ε i) := by
    have hh := (exists_seq_tendstoInMeasure_atTop_iff (hm i)).mpr (hf i)
    exact (((tendstoInMeasure_iff_dist.mp hh _ (hp i)).comp hu.tendsto_atTop).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.mpr (hp i))))
  obtain ⟨v,hv,hc⟩ := extraction_forall_of_eventually he
  have hd : TendstoInMeasure P (fun i x => dist (f i (u (v i)) x) (g i x))
      atTop (fun _ => (0:ℝ)) := by
    refine tendstoInMeasure_iff_norm.mpr fun δ hδ => ?_
    have ht := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ht (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hl.eventually (ge_mem_nhds hδ)] with i hi
    refine le_trans (measure_mono ?_) (hc i)
    intro x hx
    simp only [mem_setOf,sub_zero,Real.norm_eq_abs,abs_of_nonneg dist_nonneg] at hx
    exact le_trans hi hx
  obtain ⟨w,hw,hW⟩ := hd.exists_seq_tendsto_ae
  refine ⟨w,v ∘ w,hw,hv.comp hw,?_⟩
  filter_upwards [hW,hg] with x hx hy
  have hh := hx.add (tendsto_iff_dist_tendsto_zero.mp (hy.comp hw.tendsto_atTop))
  rw [zero_add] at hh
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hh (fun _ => dist_nonneg) (fun i => dist_triangle _ (g (w i) x) _))

theorem small_tails {f : ℕ → W → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hm : ∀ i, Measurable (f i)) (N : ℕ → ℕ) (hN : StrictMono N)
    (h : ∀ i, (∫⁻ x, f i x ^ (3/4:ℝ) ∂P) ≤ ∑' k, cost M (k + N i)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ x ∂P, Tendsto (fun j => f (v j) x) atTop (𝓝 0) := by
  let ε := fun i : ℕ => ENNReal.ofReal ((1/2:ℝ)^i)
  have he (i : ℕ) : ∀ᶠ j in atTop, (∫⁻ x, f j x ^ (3/4:ℝ) ∂P) ≤ ε i := by
    have hε : 0 < ε i := ENNReal.ofReal_pos.mpr (by positivity)
    filter_upwards [((cost_tail hM).comp hN.tendsto_atTop).eventually (ge_mem_nhds hε)] with j hj
    exact (h j).trans hj
  obtain ⟨v,hv,hv'⟩ := extraction_forall_of_eventually he
  have hg : (∑' i, ε i) ≠ ∞ := by
    unfold ε
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hh : (∫⁻ x, ∑' i, f (v i) x ^ (3/4:ℝ) ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun i => ((hm (v i)).pow_const (3/4:ℝ)).aemeasurable)]
    exact ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum hv')
  refine ⟨v,hv,?_⟩
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum (fun i =>
    (hm (v i)).pow_const (3/4:ℝ))) hh] with x hx
  have ht := ENNReal.tendsto_sum_nat_add _ hx.ne
  have ht' : Tendsto (fun i => f (v i) x ^ (3/4:ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
      (fun i => by
        simpa only [zero_add] using ENNReal.le_tsum (f := fun k => f (v (k+i)) x ^ (3/4:ℝ)) 0)
  have hu := (ENNReal.continuous_rpow_const (y := 4/3)).continuousAt.tendsto.comp ht'
  simpa only [Function.comp_def,← ENNReal.rpow_mul,show (3/4:ℝ)*(4/3) = 1 by norm_num,
    ENNReal.rpow_one,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 4/3)] using hu

end Radius
end DiskDet.TripleAction.Strip
