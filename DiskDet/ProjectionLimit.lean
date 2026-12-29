import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! The tail argument of Proposition 4.10. Matching projected laws suffices.
The comparison works across different sample spaces and does not have to
choose versions of conditional probabilities or a common coupling. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace DiskDet.ProjectionLimit
noncomputable section

variable {Ω Ω' E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {l : Filter ι}

def asProbability (μ : Measure E) (h : IsProbabilityMeasure μ) : ProbabilityMeasure E := ⟨μ,h⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem single (r : ℝ) {A : Type*} [MeasurableSpace A] (μ : Measure A) (f g : A → E) (t : Set E) :
      μ (f ⁻¹' t) ≤ μ (g ⁻¹' Metric.cthickening r t) + μ {a | r ≤ dist (f a) (g a)} := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases hd : r ≤ dist (f x) (g x)
    · exact Or.inr hd
    exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hx
      (by rw [dist_comm]; exact (lt_of_not_ge hd).le))

theorem compare (P : Measure Ω) (Q : Measure Ω') {X U : Ω → E} {Y V : Ω' → E}
    (hU : Measurable U) (hV : Measurable V) (h : P.map U = Q.map V)
    (s : Set E) {r : ℝ} (hr : 0 < r) :
    P (X ⁻¹' s) ≤
      Q (Y ⁻¹' Metric.cthickening (r+r) s) + Q {y | r ≤ dist (V y) (Y y)} +
      P {x | r ≤ dist (U x) (X x)} := by
  have hm : MeasurableSet (Metric.cthickening r s) := Metric.isClosed_cthickening.measurableSet
  have h₁ := single r P X U s
  rw [← Measure.map_apply hU hm, h, Measure.map_apply hV hm] at h₁
  have h₂ := single r Q V Y (Metric.cthickening r s)
  simp_rw [dist_comm (X _) (U _)] at h₁
  refine h₁.trans (add_le_add_right (h₂.trans (add_le_add_right (measure_mono ?_) _)) _)
  exact Set.preimage_mono (Metric.cthickening_cthickening_subset hr.le hr.le s)

/-- Convergence in law under the reweighted measures, from matching projected
laws and vanishing remainders on each of the two sides. -/
theorem of_matching [l.IsCountablyGenerated] [l.NeBot]
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (Q : Measure Ω') [IsProbabilityMeasure Q]
    {X : Ω → E} {Y : Ω' → E} {U : ι → Ω → E} {V : ι → Ω' → E}
    (hX : Measurable X) (hY : Measurable Y) (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (h : ∀ i, (P i).map (U i) = Q.map (V i))
    (h₀ : ∀ r : ℝ, 0 < r → Tendsto (fun i => P i {x | r ≤ dist (U i x) (X x)}) l (𝓝 0))
    (h₁ : ∀ r : ℝ, 0 < r → Tendsto (fun i => Q {y | r ≤ dist (V i y) (Y y)}) l (𝓝 0)) :
    Tendsto (fun i => (asProbability ((P i).map X) (Measure.isProbabilityMeasure_map hX.aemeasurable))) l
      (𝓝 (asProbability (Q.map Y) (Measure.isProbabilityMeasure_map hY.aemeasurable))) := by
  let μs : ι → ProbabilityMeasure E := fun i =>
    ⟨(P i).map X, Measure.isProbabilityMeasure_map hX.aemeasurable⟩
  let μ : ProbabilityMeasure E := ⟨Q.map Y, Measure.isProbabilityMeasure_map hY.aemeasurable⟩
  apply tendsto_of_forall_isOpen_le_liminf (μs := μs) (μ := μ)
  intro G hG
  have aux : ENNReal.ofNNReal (liminf (fun i => μs i G) l) =
      liminf (ENNReal.ofNNReal ∘ fun i => μs i G) l := by
    refine Monotone.map_liminf_of_continuousAt (F := l) ENNReal.coe_mono (μs · G)
      ENNReal.continuous_coe.continuousAt ?_ ?_
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [aux, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simp only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply le_measure_liminf_of_limsup_measure_compl_le hG.measurableSet
  have ht := tendsto_measure_cthickening_of_isClosed (μ := μ.toMeasure)
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hG.isClosed_compl
  have hx : Tendsto (fun r : ℝ => r+r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using h.add h
  apply ge_of_tendsto (ht.comp hx)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : Tendsto (fun i => μ.toMeasure (Metric.cthickening (r+r) Gᶜ) +
      Q {y | r ≤ dist (V i y) (Y y)} + P i {x | r ≤ dist (U i x) (X x)}) l
      (𝓝 (μ.toMeasure (Metric.cthickening (r+r) Gᶜ))) := by
    simpa only [add_zero] using ((tendsto_const_nhds
      (x := μ.toMeasure (Metric.cthickening (r+r) Gᶜ))).add (h₁ r hr)).add (h₀ r hr)
  refine (limsup_le_limsup ?_).trans hc.limsup_eq.le
  apply Eventually.of_forall
  intro i
  change ((P i).map X) Gᶜ ≤ ((Q.map Y) (Metric.cthickening (r+r) Gᶜ)) + _ + _
  rw [Measure.map_apply hX hG.isClosed_compl.measurableSet,
    Measure.map_apply hY Metric.isClosed_cthickening.measurableSet]
  exact compare (P i) Q (hU i) (hV i) (h i) Gᶜ hr

/-- The mean square estimates in the disk argument give the requisite tails. -/
theorem tail_of_square [SecondCountableTopology E] (P : ι → Measure Ω)
    {X : Ω → E} {U : ι → Ω → E} (hX : Measurable X) (hU : ∀ i, Measurable (U i))
    (hm : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (dist (U i x) (X x) ^ 2) ∂P i) l (𝓝 0))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => P i {x | r ≤ dist (U i x) (X x)}) l (𝓝 0) := by
  have hpos : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht := ENNReal.Tendsto.div_const hm (Or.inr hpos)
  rw [ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) (fun i => ?_)
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    (((((hU i).dist hX).pow_const 2).ennreal_ofReal).aemeasurable) hpos ENNReal.ofReal_ne_top)
  intro x hx
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hx 2)

end
end DiskDet.ProjectionLimit
