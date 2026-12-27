import DiskDet.StripEnvelope

/-! Exponential control of the entire continuous radial path on the central interval. -/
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

variable {x : FreeSample} {m n : ℕ} {t s : ℝ}
variable {A}

def budget (A : SmoothBasis) (x : FreeSample) := log (allowance A x).toReal / 21

theorem log_le {c : ℝ} (hx : allowance A x ≠ ∞) (hc : ENNReal.ofReal (exp c) ≤ allowance A x) :
    c ≤ log (allowance A x).toReal := by
  have he := ENNReal.toReal_mono hx hc
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at he
  exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

theorem budget_one (hx : allowance A x ≠ ∞) : 1 ≤ budget A x := by
  have h := log_le (c := 21) hx (le_add_right le_rfl)
  rw [budget]
  linarith

theorem fee_bound (hx : allowance A x ≠ ∞) {y : ℝ} (hf : penalty n y ≤ allowance A x) :
    y ≤ step n * budget A x := by
  by_cases h : y ≤ step n
  · exact h.trans (le_mul_of_one_le_right (by unfold step; positivity) (budget_one hx))
  have hb : 1 ≤ 2^n * y := by
    have hu := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity : (0:ℝ) ≤ 2^n)
    rwa [step,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow] at hu
  have hl := log_le hx hf
  rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num] at hl
  have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^n)
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 2) (n := n)) (show 0 ≤ 2^n*y by linarith)
  rw [step,one_div,inv_pow,le_inv_mul_iff₀ (by positivity),budget]
  nlinarith only [hl,h₁,h₂]

theorem grid_distance (hx : allowance A x ≠ ∞) {j k : ℤ} (hj : j ∈ indices 1 n)
    (hl : j ≤ k) (hu : k ≤ j + 16) :
    dist (radial A (tm n k) x) (radial A (tm n j) x) ≤ step n * budget A x := by
  let i := (k-j).toNat
  have hi : i ≤ 16 := by unfold i; omega
  have hh := charge_le A x hj hi
  rw [show k = j+i by unfold i; omega,Real.dist_eq,abs_le]
  exact ⟨neg_le.mp (by rw [neg_sub]; exact fee_bound hx (le_add_left le_rfl |>.trans hh)),
    fee_bound hx (le_add_right le_rfl |>.trans hh)⟩

theorem path_jump (hx : allowance A x ≠ ∞) (n : ℕ) (ht : |t| ≤ 1) :
    dist (sample A x (n+1) t) (sample A x n t) ≤ step (n+1) * budget A x := by
  have ht' : |t| ≤ ((1:ℕ):ℝ) := by simpa
  let j := index n t
  have hj : j * 16 ∈ indices 1 (n+1) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (index_mem n ht')
    rw [indices,Finset.mem_Icc,pow_succ,← mul_assoc,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right hl (by norm_num),mul_le_mul_of_nonneg_right hu (by norm_num)⟩
  have he : snap n t = tm (n+1) (j*16) := by
    rw [snap,tm,tm,Int.cast_mul,Int.cast_ofNat,pow_succ]
    unfold j
    field_simp
  unfold sample
  rw [he]
  apply grid_distance hx hj
  · apply Int.le_floor.mpr
    rw [Int.cast_mul,Int.cast_ofNat,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by norm_num)
  · apply Int.cast_le (R := ℝ) |>.mp
    refine (Int.floor_le _).trans ?_
    push_cast
    rw [pow_succ]
    unfold j index
    linarith [Int.lt_floor_add_one (t * 16^n)]

end Grid
end DiskDet.DiameterGreen
