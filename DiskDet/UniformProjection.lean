import DiskDet.VaryingProjection
import DiskDet.RetainedLaw

/-! # Transferring weak convergence through uniformly approximable observations -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace NearCritical
open SequenceLaw Gaussian Translation


variable {X E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem broaden (μ : Measure X) (f g : X → E) (s : Set E) (r : ℝ) :
    μ (f ⁻¹' s) ≤ μ (g ⁻¹' Metric.cthickening r s) + μ {x | r ≤ dist (f x) (g x)} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro x hx
  by_cases h : r ≤ dist (f x) (g x)
  · exact Or.inr h
  exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hx
    (by rw [dist_comm]; exact (lt_of_not_ge h).le))

theorem transfer [HasOuterApproxClosed X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto P atTop (𝓝 Q))
    {f : X → E} {g : ℕ → X → E} (hf : Measurable f) (hg : ∀ m, Continuous (g m))
    (hu : ∀ r : ℝ, 0 < r → ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      (∀ m n, (P n).toMeasure {x | r ≤ dist (f x) (g m x)} ≤ δ m) ∧
      ∀ m, Q.toMeasure {x | r ≤ dist (f x) (g m x)} ≤ δ m) :
    Tendsto (fun n => (P n).map hf.aemeasurable) atTop (𝓝 (Q.map hf.aemeasurable)) := by
  let μs := fun n => (P n).map hf.aemeasurable
  let μ := Q.map hf.aemeasurable
  apply tendsto_of_forall_isOpen_le_liminf (μs := μs) (μ := μ)
  intro G hG
  have aux : ENNReal.ofNNReal (liminf (fun i => μs i G) atTop) =
      liminf (ENNReal.ofNNReal ∘ fun i => μs i G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (μs · G)
      ENNReal.continuous_coe.continuousAt ?_ ?_
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [aux, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simp only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply le_measure_liminf_of_limsup_measure_compl_le hG.measurableSet
  have ht := tendsto_measure_cthickening_of_isClosed (μ := μ.toMeasure)
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hG.isClosed_compl
  have hx : Tendsto (fun r : ℝ => r+r) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using h'.add h'
  apply ge_of_tendsto (ht.comp hx)
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨δ,hδ,hP,hQ⟩ := hu r hr
  have hc : Tendsto (fun m => μ.toMeasure (Metric.cthickening (r+r) Gᶜ) + δ m + δ m)
      atTop (𝓝 (μ.toMeasure (Metric.cthickening (r+r) Gᶜ))) := by
    simpa only [add_zero] using ((tendsto_const_nhds
      (x := μ.toMeasure (Metric.cthickening (r+r) Gᶜ))).add hδ).add hδ
  apply ge_of_tendsto' hc
  intro m
  let T := g m ⁻¹' Metric.cthickening r Gᶜ
  have hT : IsClosed T := Metric.isClosed_cthickening.preimage (hg m)
  have hb (n : ℕ) : (μs n).toMeasure Gᶜ ≤ (P n).toMeasure T + δ m := by
    change ((P n).toMeasure.map f) Gᶜ ≤ _
    rw [Measure.map_apply hf hG.isClosed_compl.measurableSet]
    exact (broaden _ _ (g m) Gᶜ r).trans (add_le_add le_rfl (hP m n))
  refine (limsup_le_limsup (Eventually.of_forall hb)).trans ?_
  rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine add_le_add ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hT).trans ?_) le_rfl
  change _ ≤ (Q.toMeasure.map f) (Metric.cthickening (r+r) Gᶜ) + _
  rw [Measure.map_apply hf Metric.isClosed_cthickening.measurableSet]
  apply (broaden Q.toMeasure (g m) f (Metric.cthickening r Gᶜ) r).trans
  simp_rw [dist_comm (g m _) (f _)]
  exact add_le_add (measure_mono (preimage_mono (Metric.cthickening_cthickening_subset hr.le hr.le Gᶜ))) (hQ m)

end NearCritical

end DiskDet.Sobolev.Change

