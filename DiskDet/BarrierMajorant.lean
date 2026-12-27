import DiskDet.SeriesShift

/-! # A summable angular majorant uniform in both regularization scales -/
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

theorem k_mixed {n m k : ℕ} {z y : Boundary}
    (h : delta (k+1) ≤ ‖z.val-y.val‖ ∨ min n m = k) :
    K (V n z) (V m y) ≤ 2 * scale k + 2 + 2 * Real.log 2 := by
  rcases h with h | rfl
  · have hu : K (V n z) (V m y) ≤ 2 * scale (k+1) + 2 * Real.log 2 := by
      apply k_upper
      change delta (k+1) ≤ _
      linarith [(abs_le.mp (sep_triangle n m z y)).1,sep_scale n m z y]
    unfold scale at *
    push_cast at hu
    linarith
  · rcases le_total n m with h|h
    · rw [min_eq_left h,kernel_sym]
      linarith [k_scale m n y z]
    · rw [min_eq_right h]
      linarith [k_scale n m z y]

theorem mixed_bound {a b : ℝ} (ha : 0 < a) {l n m k : ℕ} (hl : l ≤ k) (hn : k ≤ n) (hm : k ≤ m)
    {z y : Boundary} (hd : ‖z.val - y.val‖ ≤ delta k)
    (hs : delta (k+1) ≤ ‖z.val-y.val‖ ∨ min n m = k) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) ≤ pairBound a b k := by
  let D := -a^2*scale n/4 -a^2*scale m/4 + a/2*b*scale k
  let T := fun x => Real.exp (a/2 * X n x z + a/2 * X m x y + (-a/2) * X k x z + D)
  have hb (x) : G a b l n x z * G a b l m x y ≤ ENNReal.ofReal (T x) := by
    apply le_trans (mul_le_mul_of_nonneg_left (G_le a b l m x y) (zero_le (G a b l n x z)))
    unfold G
    split
    next hx =>
      rw [← ENNReal.ofReal_mul (Wpos _ _ _ _).le,Weq,Weq,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      unfold T D
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hx k hl) ha.le]
    next => simp
  apply le_trans (lintegral_mono hb)
  unfold T pairBound
  rw [exp_three]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have hd' : ‖y.val - z.val‖ ≤ delta k := by rw [norm_sub_rev]; exact hd
  have hz : ‖z.val - z.val‖ ≤ delta k := by simpa using (delta_pos k).le
  have hp : 0 ≤ a^2/4 := by positivity
  unfold D rate
  linarith only [mul_le_mul_of_nonneg_left (k_mixed hs) hp,
    mul_le_mul_of_nonneg_left (k_lower hm hd') hp,
    mul_le_mul_of_nonneg_left (k_lower hn hz) hp]


def majorant (a b : ℝ) (l : ℕ) (z y : Boundary) :=
  (∑' j, shell a b (j+l) z y) + farBound a l

theorem majorant_mean (a b : ℝ) (l : ℕ) (z : Boundary) :
    (∫⁻ y, majorant a b l z y ∂arcLaw) ≤ pairTail a b l + farBound a l := by
  unfold majorant
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun j => (shell_meas a b (j+l) z).aemeasurable)]
  exact add_le_add (ENNReal.tsum_le_tsum fun j => shell_bound a b (j+l) z) le_rfl

theorem mixed_majorant {a : ℝ} (ha : 0 < a) (b : ℝ) {l n m : ℕ}
    (hn : l ≤ n) (hm : l ≤ m) (z y : Boundary) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) ≤ majorant a b l z y := by
  by_cases hd : ‖z.val-y.val‖ ≤ delta l
  · apply le_add_right
    let P (i : ℕ) := ‖z.val-y.val‖ ≤ delta i
    let k := Nat.findGreatest P (min n m)
    have hl := le_min hn hm
    have hk : k ≤ min n m := Nat.findGreatest_le _
    have hlk : l ≤ k := Nat.le_findGreatest hl hd
    have hb : ‖z.val - y.val‖ ≤ delta k := Nat.findGreatest_spec (P := P) hl hd
    have hs : delta (k+1) ≤ ‖z.val-y.val‖ ∨ min n m = k := by
      by_cases h : min n m = k
      · exact Or.inr h
      · exact Or.inl (le_of_not_ge (Nat.findGreatest_is_greatest (P := P)
          (show k < k+1 by omega) (by omega : k+1 ≤ min n m)))
    apply le_trans _ (ENNReal.le_tsum (f := fun j => shell a b (j+l) z y) (k-l))
    have hy : y ∈ arc z (delta k) := by
      change ‖y.val-z.val‖ ≤ _
      rw [norm_sub_rev]
      exact hb
    rw [Nat.sub_add_cancel hlk,shell,indicator_of_mem hy]
    exact mixed_bound ha hlk (le_min_iff.mp hk).1 (le_min_iff.mp hk).2 hb hs
  unfold majorant
  apply le_add_left
  have hk : K (V n z) (V m y) ≤ 2 * scale l + 2 * Real.log 2 := by
    apply k_upper
    change delta l ≤ _
    linarith [(abs_le.mp (sep_triangle n m z y)).1,sep_scale n m z y]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (W a n x z * W a m x y) ∂Pstd := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [ENNReal.ofReal_mul (Wpos a n x z).le]
      exact mul_le_mul' (G_le _ _ _ _ _ _) (G_le _ _ _ _ _ _)
    _ = ENNReal.ofReal (Real.exp (a^2/4 * K (V n z) (V m y))) :=
      cross_density a (Rpos _) (Rlt _) (Rpos _) (Rlt _) z y
    _ ≤ farBound a l :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk (by positivity)))

end Barrier

end Chart
end DiskDet.Sobolev

