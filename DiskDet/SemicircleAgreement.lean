import DiskDet.SemicircleTransport

/-! # Mean square agreement of the retained parts on a common sample -/
open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000
variable (B : SmoothBasis) {a b C : ℝ} {l : ℕ}
variable {g : Boundary → ℝ≥0∞} {m : ℕ → ℕ} {u : ℕ → ℝ}

theorem cross_mean_square (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (hl : pairTail a b l ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) (hp' : ∀ i, 0 < u i)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫⁻ ω, gapSq (retainedTest B a b C (u i) l (edgeTest g) ω)
      (radialSegment a b C l (m i) (edgeTest g) ω) ∂freeSource) atTop (𝓝 0) := by
  let f := edgeTest g
  let U := fun i => retainedTest B a b C (u i) l f
  let V := fun i => radialSegment a b C l (m i) f
  let T := retainedTarget a b C l f
  let M := fun i => ∫⁻ ω, U i ω * V i ω ∂freeSource
  have hf := edgeTest_meas hg
  have hf' := edgeTest_unit hg'
  have hs := retained_product_limit B ha hab hb hC l hf hf' hu hu
  have ht := radialSegment_limit B ha hab C hl hg hg' hm
  have hd : T ≤ retainedBudget a b C l := by
    apply le_of_tendsto hs
    filter_upwards [within_barrier hu l] with i hi
    exact retained_product_bound B ha hab hi.1 hi.1 hi.2 hi.2 C hf hf'
  have hT := (hd.trans_lt (retainedBudget_lt hC hb l)).ne
  have hM : T ≤ liminf M atTop := retainedTarget_le_cross B ha hab C l hf hf' hp' hu hm
  have hc : Tendsto (fun i => min T (M i)) atTop (𝓝 T) := by
    refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
    · filter_upwards [eventually_lt_of_lt_liminf (hy.trans_le hM)] with i hi
      exact lt_min hy hi
    · exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hy
  have he := ENNReal.Tendsto.sub (hs.add ht) (hc.add hc)
    (Or.inl (ENNReal.add_ne_top.mpr ⟨hT,hT⟩))
  change Tendsto _ atTop (𝓝 (T + T - (T + T))) at he
  rw [tsub_self] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [within_barrier hu l] with i hi
  have hfin : min T (M i) ≠ ⊤ :=
    ((min_le_left _ _).trans_lt (lt_top_iff_ne_top.mpr hT)).ne
  apply ENNReal.le_sub_of_add_le_right (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩)
  have hi' : (∫⁻ ω, gapSq (U i ω) (V i ω) + (U i ω * V i ω + U i ω * V i ω) ∂freeSource) =
      ∫⁻ ω, U i ω * U i ω + V i ω * V i ω ∂freeSource := by
    apply lintegral_congr_ae
    filter_upwards [retained_ae_finite B ha hab hb hC hi.1 hi.2 hf hf'] with ω hω
    have hn : V i ω ≠ ⊤ := by
      unfold V f
      rw [radialSegment_eq B]
      exact test_finite _ _ _ _ (window_unit C hg') _
    exact gap_decomp hω hn
  have hx : Measurable (U i) := retainedTest_meas B hi.1 a b C l hf
  have hy : Measurable (V i) := radialSegment_meas _ _ _ _ _ hf
  rw [lintegral_add_right _ ((hx.mul hy).add (hx.mul hy)),lintegral_add_left (hx.mul hy),
    lintegral_add_left (hx.mul hx)] at hi'
  exact le_trans (add_le_add le_rfl (add_le_add (min_le_right T (M i)) (min_le_right T (M i)))) hi'.le

theorem cross_mean_distance (ha : 0 < a) (hab : a < b) (hb : rate a b < 1)
    (hC : 0 ≤ C) (hl : pairTail a b l ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ z, g z ≤ 1) (hp' : ∀ i, 0 < u i)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫⁻ ω, edist (retainedTest B a b C (u i) l (edgeTest g) ω).toReal
      (radialSegment a b C l (m i) (edgeTest g) ω).toReal ∂freeSource) atTop (𝓝 0) := by
  rw [← limsup_zero]
  apply le_antisymm _ (zero_le _)
  have hpos := ENNReal.tendsto_ofReal
    (show Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) from scale_top.inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hpos
  apply ge_of_tendsto hpos
  apply Eventually.of_forall
  intro n
  let ε := (scale n)⁻¹
  have hp : 0 < ε := inv_pos.mpr (scale_pos _)
  have hz := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ε⁻¹)
    (cross_mean_square B ha hab hb hC hl hg hg' hp' hu hm) (Or.inr ENNReal.ofReal_ne_top)
  have he := (hz.const_add (ENNReal.ofReal ε)).limsup_eq
  rw [mul_zero,add_zero] at he
  apply le_trans _ he.le
  refine limsup_le_limsup ?_
  apply Eventually.of_forall
  intro i
  have h := lintegral_mono (μ := freeSource) (fun ω =>
    dist_estimate (retainedTest B a b C (u i) l (edgeTest g) ω)
      (radialSegment a b C l (m i) (edgeTest g) ω) hp)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

end DiskDet.Semicircle
end
