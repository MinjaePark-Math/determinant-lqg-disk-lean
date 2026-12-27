import DiskDet.WeakRiesz

/-! # One almost surely Cauchy subsequence for countably many readings -/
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

theorem double_tail (D : ℕ → ℕ → ℝ≥0∞)
    (h : ∀ s t : ℕ → ℕ, Tendsto s atTop atTop → Tendsto t atTop atTop →
      Tendsto (fun i => D (s i) (t i)) atTop (𝓝 0)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, D n m ≤ ε := by
  by_contra! he
  choose s hs t ht hst using he
  have h1 := h s t (tendsto_atTop_mono hs tendsto_id) (tendsto_atTop_mono ht tendsto_id)
  obtain ⟨i,hi⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact (hst i).not_ge (le_of_lt hi)

theorem select_readings (F : ℕ → ℕ → (ℕ → ℝ) → ℝ)
    (hF : ∀ j n, Measurable (F j n))
    (h : ∀ j, ∀ s t : ℕ → ℕ, Tendsto s atTop atTop → Tendsto t atTop atTop →
      Tendsto (fun i => ∫⁻ x, edist (F j (s i) x) (F j (t i) x) ∂Pstd) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂Pstd, ∀ j, CauchySeq (fun n => F j (s n) x) := by
  let D := fun j n m => ∫⁻ x, edist (F j n x) (F j m x) ∂Pstd
  choose N hN using fun k j => double_tail (D j) (h j) (ENNReal.ofReal (delta k))
    (ENNReal.ofReal_pos.mpr (delta_pos k))
  let M (k) := (Finset.range (k+1)).sup (N k)
  let s (n : ℕ) := n + (Finset.range (n+1)).sup M
  have hM (k : ℕ) : M k ≤ s k :=
    (Finset.le_sup (f := M) (Finset.mem_range.mpr (by omega : k < k+1))).trans
      (Nat.le_add_left _ _)
  have hs : StrictMono s := by
    intro i j hij
    have hsub : Finset.range (i+1) ⊆ Finset.range (j+1) := Finset.range_mono (by omega)
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono hsub)
  refine ⟨s,hs,ae_all_iff.mpr fun j => ?_⟩
  let d := fun k x => edist (F j (s (k+j)) x) (F j (s (k+1+j)) x)
  have hd (k) : (∫⁻ x, d k x ∂Pstd) ≤ ENNReal.ofReal (delta k) := by
    have hj : N (k+j) j ≤ s (k+j) :=
      (Finset.le_sup (f := N (k+j)) (Finset.mem_range.mpr (by omega : j < k+j+1))).trans
        (hM (k+j))
    exact (hN (k+j) j _ hj _ (hj.trans (hs.monotone (by omega : k+j ≤ k+1+j)))).trans
      (ENNReal.ofReal_le_ofReal (delta_anti (by omega)))
  have hm (k) : Measurable (d k) := (hF j _).edist (hF j _)
  have hfin : (∫⁻ x, ∑' k, d k x ∂Pstd) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hd).trans_lt
    simp only [delta]
    simpa using (lt_top_iff_ne_top.mpr (series (t := 1) one_pos 0))
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hfin] with x hx
  apply (cauchySeq_shift j).mp
  apply cauchySeq_of_summable_dist
  simpa only [d,edist_dist,ENNReal.toReal_ofReal dist_nonneg] using ENNReal.summable_toReal hx.ne

end Barrier

end Chart
end DiskDet.Sobolev

