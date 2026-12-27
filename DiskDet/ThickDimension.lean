import DiskDet.ThickCarrier

/-! # Hausdorff cost of the high-center cover -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Thick

open scoped Classical

def weight (b d : ℝ) (k : ℕ) (y : Boundary) :=
  (high b k y).indicator (fun _ => ENNReal.ofReal (delta k) ^ d)

theorem weight_mean {b : ℝ} (hb : 0 < b) (d : ℝ) (k : ℕ) (y : Boundary) :
    (∫⁻ x, weight b d k y x ∂Pstd) ≤ ENNReal.ofReal (delta k) ^ d * hit b k := by
  rw [weight,lintegral_indicator (high_meas b k y),setLIntegral_const]
  exact mul_le_mul_left' (high_bound hb k y) _

theorem kept_diam (b : ℝ) (x : ℕ → ℝ) (k : ℕ) (i : Fin (count k)) :
    EMetric.diam (kept b x k i) ≤ ENNReal.ofReal (delta k) := by
  unfold kept
  split
  · exact cell_diam k _
  · simp

theorem kept_cost {d : ℝ} (hd : 0 < d) (b : ℝ) (x : ℕ → ℝ) (k : ℕ) (i : Fin (count k)) :
    EMetric.diam (kept b x k i) ^ d ≤ weight b d k (center k i) x := by
  by_cases h : x ∈ high b k (center k i)
  · rw [weight,indicator_of_mem h]
    exact ENNReal.rpow_le_rpow (kept_diam b x k i) hd.le
  · rw [kept,if_neg h,EMetric.diam_empty,ENNReal.zero_rpow_of_pos hd]
    exact zero_le _

theorem carrier_dim {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hbd : 1-b^2/4 < d) :
    ∀ᵐ x ∂Pstd, dimH (carrier b x) ≤ ENNReal.ofReal d := by
  have h := finite_series (f := fun k i => weight b d k (center k i))
    (fun k i => measurable_const.indicator (high_meas _ _ _))
    (fun k i => weight_mean hb d k _) (hit_sum hd hbd)
  filter_upwards [h] with x hx
  have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
  have hr : Tendsto (fun k => ENNReal.ofReal (delta k)) atTop (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp Frostman.shrink
  rw [carrier,dimH_iUnion,ENNReal.ofReal_eq_coe_nnreal hd.le]
  refine iSup_le fun l => dimH_le_of_hausdorffMeasure_ne_top ?_
  have hcover : ∀ᶠ k in atTop, (⋂ j ≥ l, chosen b x j) ⊆ ⋃ i, kept b x k i := by
    filter_upwards [eventually_ge_atTop l] with k hk
    exact iInter₂_subset k hk
  have hh := Measure.hausdorffMeasure_le_liminf_sum d _ _ hr (kept b x)
    (Eventually.of_forall (kept_diam b x)) hcover
  have he : (fun k => ∑ i, EMetric.diam (kept b x k i) ^ d) ≤ᶠ[atTop]
      (fun k => ∑ i, weight b d k (center k i) x) :=
    Eventually.of_forall fun k => Finset.sum_le_sum fun i _ => kept_cost hd b x k i
  exact ne_of_lt ((hh.trans (liminf_le_liminf he)).trans_lt
    (hz.liminf_eq.trans_lt ENNReal.zero_lt_top))

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

