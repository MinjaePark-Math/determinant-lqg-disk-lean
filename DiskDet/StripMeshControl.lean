import DiskDet.StripMeshTail

/-! A summable uniform estimate for the grid approximations to the radial process. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open scoped ENNReal
namespace Grid
variable (A : SmoothBasis)

def tm (n : ℕ) (j : ℤ) := (j : ℝ) / 16^n

def indices (m n : ℕ) : Finset ℤ :=
  Finset.Icc (-(m:ℤ) * 16^n) ((m:ℤ) * 16^n)

def bad (m i n : ℕ) :=
  ⋃ j ∈ indices m n, {x | step n ≤
    dist (radial A (tm n (j+i)) x) (radial A (tm n j) x)}

theorem indices_card (m n : ℕ) :
    ((indices m n).card:ℝ) ≤ (2*m+1) * 16^n := by
  have hh : (indices m n).card = 2*m*16^n+1 := by
    rw [indices,Int.card_Icc]
    have he : (m:ℤ)*16^n+1 - -↑m*16^n = ((↑(2*m*16^n+1:ℕ)):ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  rw [hh]
  push_cast
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := n)]

theorem bad_price (m n : ℕ) {i : ℕ} (hi : i ≤ 16) :
    freeSource (bad A m i n) ≤ ENNReal.ofReal ((2*m+1) * 2 * (16^n * price n)) := by
  have hp : 0 < price n := exp_pos _
  unfold bad
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine le_trans (b := ∑ _j ∈ indices m n, (ENNReal.ofReal (price n) + ENNReal.ofReal (price n)))
    (Finset.sum_le_sum (fun j _ => distance_tail A n ?_)) ?_
  · rw [tm,tm,← sub_div,Int.cast_add,Int.cast_natCast,add_sub_cancel_left,
      abs_of_nonneg (by positivity),div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hi
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_add hp.le hp.le,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (indices_card m n) (by positivity :
    0 ≤ price n + price n)).trans ?_
  exact le_of_eq (by ring)

theorem eventually_good (m : ℕ) :
    ∀ᵐ x ∂freeSource, ∀ᶠ n in atTop, ∀ i ≤ 16, x ∉ bad A m i n := by
  have h (i : ℕ) (hi : i ≤ 16) : ∀ᵐ x ∂freeSource, ∀ᶠ n in atTop, x ∉ bad A m i n := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (price_sum.mul_left ((2*m+1:ℝ)*2)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun n => bad_price A m n hi)
  have hh : ∀ᵐ x ∂freeSource, ∀ i : ℕ, i ≤ 16 → ∀ᶠ n in atTop, x ∉ bad A m i n :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  filter_upwards [hh] with x hx
  simpa only [Finset.mem_range,show (17:ℕ) = Nat.succ 16 from rfl,Nat.lt_succ_iff] using
    (Finset.eventually_all (Finset.range 17) (l := atTop)
      (p := fun i n => x ∉ bad A m i n)).mpr
      (fun i hi => hx i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end Grid
end DiskDet.DiameterGreen
