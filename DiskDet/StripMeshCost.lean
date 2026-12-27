import DiskDet.StripDriver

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

def penalty (n : ℕ) (y : ℝ) := ENNReal.ofReal (exp ((22 * 4^n)*y - 2^n))

def fee (n : ℕ) (t s : ℝ) (x : FreeSample) :=
  penalty n (radial A t x - radial A s x)

theorem fee_meas (n : ℕ) (t s : ℝ) : Measurable (fee A n t s) :=
  ((measurable_const.mul ((radial_meas A t).sub (radial_meas A s))).sub
    measurable_const).exp.ennreal_ofReal

def feeLimit := ENNReal.ofReal (exp 7744)

theorem fee_mean (n : ℕ) {s t : ℝ} (h : |t-s| * 16^n ≤ 16) :
    (∫⁻ x, fee A n t s x ∂freeSource) ≤ feeLimit * ENNReal.ofReal (price n) := by
  let X := radial A t - radial A s
  let l : ℝ := 22 * 4^n
  have he : mgf X freeSource l = exp (484 * (|t-s| * 16^n)) := by
    unfold l
    rw [mgf_gaussianReal (increment_law A t s).map_eq,NNReal.coe_mul,
      coe_toNNReal _ (abs_nonneg _),NNReal.coe_ofNat,mul_pow,← pow_mul,mul_comm n 2,pow_mul]
    norm_num
    ring_nf
  have hi : Integrable (fun x => exp (l * X x)) freeSource :=
    mgf_pos_iff.mp (he.symm ▸ exp_pos _)
  have hh (x) : fee A n t s x =
      ENNReal.ofReal (exp (l * X x)) * ENNReal.ofReal (exp (-(2^n))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    rfl
  simp_rw [hh]
  rw [lintegral_mul_const _ (measurable_const.mul
      (show Measurable X from (radial_meas A _).sub (radial_meas A _))).exp.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  unfold mgf at he
  rw [he,feeLimit,price,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

def charge (n : ℕ) (j : ℤ) (i : ℕ) (x : FreeSample) :=
  fee A n (tm n (j+i)) (tm n j) x + fee A n (tm n j) (tm n (j+i)) x

theorem charge_meas (n : ℕ) (j : ℤ) (i : ℕ) : Measurable (charge A n j i) :=
  (fee_meas A _ _ _).add (fee_meas A _ _ _)

theorem charge_mean (n : ℕ) (j : ℤ) {i : ℕ} (hi : i ≤ 16) :
    (∫⁻ x, charge A n j i x ∂freeSource) ≤
      (feeLimit + feeLimit) * ENNReal.ofReal (price n) := by
  have hh : |tm n (j+i)-tm n j| * 16^n ≤ 16 := by
    rw [tm,tm,← sub_div,Int.cast_add,Int.cast_natCast,add_sub_cancel_left,
      abs_of_nonneg (by positivity),div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hi
  unfold charge
  rw [lintegral_add_left (fee_meas A _ _ _),add_mul]
  exact add_le_add (fee_mean A _ hh) (fee_mean A _ (by rw [abs_sub_comm]; exact hh))

end Grid
end DiskDet.DiameterGreen
