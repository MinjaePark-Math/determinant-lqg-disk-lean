import DiskDet.BarrierDrift
import DiskDet.BarrierPaths

/-! # Stability of the infinite barrier under two distinct approaching insertions -/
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

def pass (a b : ℝ) (l : ℕ) (v w : ℂ) (x : ℕ → ℝ) (z : Boundary) : Prop :=
  ∀ k ≥ l, shifted a v w x z k ≤ b * scale k

theorem pass_swap (a b : ℝ) (l : ℕ) (v w : ℂ) (x : ℕ → ℝ) (z : Boundary) :
    pass a b l v w x z ↔ pass a b l w v x z := by
  unfold pass shifted
  simp only [add_right_comm (X _ x z) (a/2 * K _ v) (a/2 * K _ w)]

theorem eventual_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) {z y : Boundary} (h : z ≠ y) :
    ∀ᵐ x ∂Pstd, ∀ᶠ k in atTop, ∀ n m : ℕ,
      shifted a (V n z) (V m y) x z k ≤ b * scale k := by
  have hp : 0 < (b-a)/2 := by linarith
  have ht := scale_top.const_mul_atTop hp
  filter_upwards [upper_eventually hp z] with x hx
  filter_upwards [hx,Filter.tendsto_atTop.mp ht (a * Real.log 2 + a/2 * kernelBound z y)]
    with k hk hd n m
  have hs : K (V k z) (V n z) ≤ 2 * scale k + 2 * Real.log 2 := by
    rw [kernel_sym]
    exact k_scale n k z z
  unfold shifted
  linarith only [hd,hk,mul_le_mul_of_nonneg_left hs ha.le,
    mul_le_mul_of_nonneg_left (k_distance h k m) ha.le]

theorem pass_stable {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) :
    ∀ᵐ x ∂Pstd, ∀ᶠ i in atTop,
      pass a b l (V (s i) z) (V (t i) y) x z ↔ pass a b l z.val y.val x z := by
  have hn : ∀ᵐ x ∂Pstd, ∀ k, shifted a z.val y.val x z k ≠ b * scale k := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [X_neq z k (b * scale k - a/2*K (V k z) z.val - a/2*K (V k z) y.val)]
      with x hx he
    apply hx
    unfold shifted at he
    linarith
  filter_upwards [eventual_upper ha hab h,hn] with x hx hne
  by_cases hp : pass a b l z.val y.val x z
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hx
    have hf : ∀ᶠ i in atTop, ∀ k ∈ (↑(Finset.range N) : Set ℕ), l ≤ k →
        shifted a (V (s i) z) (V (t i) y) x z k ≤ b * scale k := by
      rw [eventually_all_finite (Finset.range N).finite_toSet]
      intro k _
      by_cases hk : l ≤ k
      · have hd := lt_of_le_of_ne (hp k hk) (hne k)
        filter_upwards [(shift_limit a x z y z k hs ht).eventually (gt_mem_nhds hd)] with i hi _
        exact le_of_lt hi
      · exact Eventually.of_forall fun _ h' => (hk h').elim
    filter_upwards [hf] with i hi
    refine iff_of_true (fun k hk => ?_) hp
    rcases lt_or_ge k N with hlt|hge
    · exact hi k (Finset.mem_range.mpr hlt) hk
    · exact hN k hge _ _
  · have hbad := hp
    unfold pass at hbad
    push_neg at hbad
    obtain ⟨k,hk,hk'⟩ := hbad
    filter_upwards [(shift_limit a x z y z k hs ht).eventually (lt_mem_nhds hk')] with i hi
    exact iff_of_false (fun hv => not_le_of_gt hi (hv k hk)) hp

end Barrier

end Chart
end DiskDet.Sobolev

