import DiskDet.StripMeshCost

/-! An integrable majorant for every rescaled grid increment. -/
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

def part (n : ℕ) (x : FreeSample) :=
  ∑ j ∈ indices 1 n, ∑ i ∈ Finset.range 17, charge A n j i x

def allowance (x : FreeSample) := ENNReal.ofReal (exp 21) + ∑' n, part A n x

theorem part_meas (n : ℕ) : Measurable (part A n) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ => charge_meas A _ _ _

theorem allowance_meas : Measurable (allowance A) :=
  measurable_const.add (Measurable.ennreal_tsum (part_meas A))

theorem part_mean (n : ℕ) :
    (∫⁻ x, part A n x ∂freeSource) ≤
      (feeLimit+feeLimit) * 51 * ENNReal.ofReal (16^n * price n) := by
  unfold part
  rw [lintegral_finset_sum _ (fun _ _ => Finset.measurable_sum _ fun _ _ =>
    charge_meas A _ _ _)]
  refine le_trans (b := ∑ _j ∈ indices 1 n, ∑ _i ∈ Finset.range 17,
    (feeLimit+feeLimit)*ENNReal.ofReal (price n)) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [lintegral_finset_sum _ (fun _ _ => charge_meas A _ _ _)]
    exact Finset.sum_le_sum (fun i hi => charge_mean A _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_range,
    ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast]
  have hh := ENNReal.ofReal_le_ofReal (indices_card 1 n)
  norm_num [ENNReal.ofReal_mul,ENNReal.ofReal_pow] at hh ⊢
  refine (mul_le_mul_of_nonneg_right hh (zero_le _)).trans ?_
  exact le_of_eq (by ring)

theorem allowance_int : (∫⁻ x, allowance A x ∂freeSource) ≠ ∞ := by
  unfold allowance
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun n => (part_meas A n).aemeasurable)]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum (part_mean A))⟩
  rw [ENNReal.tsum_mul_left]
  unfold feeLimit
  exact ENNReal.mul_ne_top (by finiteness) price_sum.tsum_ofReal_ne_top

theorem charge_le (x : FreeSample) {j : ℤ} (hj : j ∈ indices 1 n) {i : ℕ} (hi : i ≤ 16) :
    charge A n j i x ≤ allowance A x := by
  refine le_add_left (le_trans ?_ (ENNReal.le_tsum (f := fun l => part A l x) n))
  exact (Finset.single_le_sum (f := fun i => charge A n j i x)
    (fun _ _ => zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range 17, charge A n j i x)
        (fun _ _ => zero_le _) hj)

end Grid
end DiskDet.DiameterGreen
