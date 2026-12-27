import DiskDet.BulkLimit
import DiskDet.ChartLimit
import Mathlib.MeasureTheory.Function.Egorov

/-! # Passing the independent bulk through a critical limit

The bulk decoder need not be continuous everywhere. Its input coordinates
have exactly the same Gaussian marginal at every parameter. By Egorov,
the series is continuous off an open set of arbitrarily small common
probability. This bypasses a separate compactness argument for remainders. -/
open Filter MeasureTheory Topology Set TopologicalSpace
open scoped ENNReal NNReal
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
namespace DiskDet.Sobolev
noncomputable section
open SequenceLaw Readout
variable (B : SmoothBasis)

/-- The Gaussian reconstruction is continuous on a closed set of
arbitrarily large product probability. -/
theorem bulk_lusin (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ K : Set (ℕ → ℝ), IsClosed K ∧ source 1 Kᶜ ≤ ε ∧
      ContinuousOn (field id (bulk B.e)) K := by
  let f := fun n x => partialSum (bulk B.e) n x
  have hf (n : ℕ) : Continuous (f n) := by unfold f partialSum; fun_prop
  have hp : 0 < (ε : ℝ) / 2 := by positivity
  obtain ⟨S,hS,hm,hu⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n => (hf n).stronglyMeasurable) (measurable_field _ _).stronglyMeasurable
    (bulk_ae B (by norm_num : (0:ℝ)<1)) hp
  obtain ⟨U,hSU,hU,_,hu'⟩ := hS.exists_isOpen_diff_lt (μ := source 1) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨Uᶜ,hU.isClosed_compl,?_,(hu.continuousOn
    (Eventually.of_forall fun n => (hf n).continuousOn)).mono (compl_subset_compl.mpr hSU)⟩
  rw [compl_compl]
  calc
    source 1 U ≤ source 1 S + source 1 (U \ S) :=
      (measure_mono (show U ⊆ S ∪ U \ S from by tauto_set)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((ε:ℝ)/2) + ENNReal.ofReal ((ε:ℝ)/2) := add_le_add hm hu'.le
    _ = _ := by rw [← ENNReal.ofReal_add hp.le hp.le,add_halves,ENNReal.ofReal_coe_nnreal]

variable {X ι : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

def recoverPair (code : X → ℕ → ℝ) (x : X) := (field id (bulk B.e) (code x), x)

omit [PseudoMetrizableSpace X] [SecondCountableTopology X] in
theorem measurable_recoverPair {code : X → ℕ → ℝ} (hc : Continuous code) :
    Measurable (recoverPair B code) :=
  ((measurable_field _ _).comp hc.measurable).prodMk measurable_id

/-- A weak limit with a fixed Gaussian coordinate marginal retains that
marginal and supports joint convergence of the reconstructed GFF. -/
theorem recover_limit {code : X → ℕ → ℝ} (hc : Continuous code)
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto μs l (𝓝 μ)) (hg : ∀ i, (μs i).toMeasure.map code = source 1) :
    μ.toMeasure.map code = source 1 ∧
    Tendsto (fun i => (μs i).map (measurable_recoverPair B hc).aemeasurable) l
      (𝓝 (μ.map (measurable_recoverPair B hc).aemeasurable)) := by
  have hμ : μ.toMeasure.map code = source 1 := by
    let γ : ProbabilityMeasure (ℕ → ℝ) := ⟨source 1,inferInstance⟩
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h hc
    have he (i : ι) : (μs i).map hc.measurable.aemeasurable = γ :=
      ProbabilityMeasure.toMeasure_injective (hg i)
    simp_rw [he] at hm
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm tendsto_const_nhds)
  refine ⟨hμ,?_⟩
  let νs := fun i => (μs i).map (measurable_recoverPair B hc).aemeasurable
  let ν := μ.map (measurable_recoverPair B hc).aemeasurable
  apply tendsto_of_forall_isOpen_le_liminf (μs := νs) (μ := ν)
  intro G hG
  have aux : ENNReal.ofNNReal (liminf (fun i => νs i G) l) =
      liminf (ENNReal.ofNNReal ∘ fun i => νs i G) l := by
    refine Monotone.map_liminf_of_continuousAt (F := l) ENNReal.coe_mono (νs · G)
      ENNReal.continuous_coe.continuousAt ?_ ?_
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [aux, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simp only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  apply le_measure_liminf_of_limsup_measure_compl_le hG.measurableSet
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨K,hK,hk,hu⟩ := bulk_lusin B ε hε
  let T := code ⁻¹' K ∩ recoverPair B code ⁻¹' Gᶜ
  have ht : IsClosed T := by
    have hf : ContinuousOn (recoverPair B code) (code ⁻¹' K) :=
      (hu.comp hc.continuousOn (mapsTo_preimage _ _)).prodMk continuousOn_id
    exact hf.preimage_isClosed_of_isClosed (hK.preimage hc) hG.isClosed_compl
  have hb (i : ι) : (νs i).toMeasure Gᶜ ≤ (μs i).toMeasure T + ε := by
    have hbad : (μs i).toMeasure (code ⁻¹' Kᶜ) ≤ ε := by
      rw [← Measure.map_apply hc.measurable hK.isOpen_compl.measurableSet,hg]
      exact hk
    rw [show (νs i).toMeasure = (μs i).toMeasure.map (recoverPair B code) from rfl,
      Measure.map_apply (measurable_recoverPair B hc) hG.measurableSet.compl]
    refine (measure_mono (show recoverPair B code ⁻¹' Gᶜ ⊆ T ∪ (code ⁻¹' Kᶜ) from ?_)).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
    intro x hx
    by_cases hx' : code x ∈ K
    · exact Or.inl ⟨hx',hx⟩
    · exact Or.inr hx'
  refine (limsup_le_limsup (Eventually.of_forall hb)).trans ?_
  rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
  refine add_le_add ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h ht).trans ?_) le_rfl
  rw [show ν.toMeasure = μ.toMeasure.map (recoverPair B code) from rfl,
    Measure.map_apply (measurable_recoverPair B hc) hG.measurableSet.compl]
  exact measure_mono inter_subset_right

end
end DiskDet.Sobolev
