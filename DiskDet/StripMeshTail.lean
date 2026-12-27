import DiskDet.StripIndependence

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

def step (n : ℕ) := (1/2:ℝ)^n

def price (n : ℕ) := exp (16 - (2:ℝ)^n)

theorem increment_tail (n : ℕ) {t s : ℝ} (h : |t-s| * 16^n ≤ 16) :
    freeSource {x | step n ≤ radial A t x - radial A s x} ≤ ENNReal.ofReal (price n) := by
  let X := radial A t - radial A s
  have he : mgf X freeSource (4^n) = exp (|t-s| * 16^n) := by
    rw [mgf_gaussianReal (increment_law A t s).map_eq,NNReal.coe_mul,
      coe_toNNReal _ (abs_nonneg _),NNReal.coe_ofNat,← pow_mul,mul_comm n 2, pow_mul]
    norm_num
    ring_nf
  have hi : Integrable (fun x => exp (4^n * X x)) freeSource :=
    mgf_pos_iff.mp (he.symm ▸ exp_pos _)
  have hb := measure_ge_le_exp_mul_mgf (step n) (by positivity) hi
  rw [he,← exp_add,step,neg_mul,← mul_pow,show (4:ℝ)*(1/2) = 2 by norm_num] at hb
  apply le_trans (b := ENNReal.ofReal (freeSource.real {x | step n ≤ X x}))
  · rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact le_rfl
  exact ENNReal.ofReal_le_ofReal (hb.trans (exp_le_exp.mpr (by linarith)))

theorem distance_tail (n : ℕ) {t s : ℝ} (h : |t-s| * 16^n ≤ 16) :
    freeSource {x | step n ≤ dist (radial A t x) (radial A s x)} ≤
      ENNReal.ofReal (price n) + ENNReal.ofReal (price n) := by
  have hr := increment_tail A n (t := s) (s := t) (by rwa [abs_sub_comm])
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (increment_tail A n h) hr))
  intro x hx
  rw [mem_setOf,Real.dist_eq,le_abs] at hx
  exact hx.imp_right (fun h => by rw [neg_sub] at h; exact h)

theorem price_sum : Summable (fun n : ℕ => (16:ℝ)^n * price n) := by
  have hb : ∀ n : ℕ, 4*(n:ℝ)-8 ≤ 2^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases lt_or_ge n 3 with h|h
      · interval_cases n <;> norm_num
      rw [Nat.cast_succ,pow_succ]
      linarith [show (3:ℝ) ≤ n by exact_mod_cast h]
  have hr : 16 * exp (-4) < 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    have hh := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    rw [show (4:ℝ) = (↑(4:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact lt_of_le_of_lt (by norm_num : (16:ℝ) ≤ 2^4) (by gcongr; linarith)
  have hs := (summable_geometric_of_lt_one (by positivity) hr).mul_left (exp 24)
  refine Summable.of_nonneg_of_le (fun n => by unfold price; positivity) (fun n => ?_) hs
  rw [mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hb n])) (by positivity)

end Grid
end DiskDet.DiameterGreen
