import DiskDet.StripLocalDual
import DiskDet.CayleyKernel
import DiskDet.StripDrift

/-! Horizontal strip time and the logarithmic Jacobian. The two ends
are at −1 and 1 in the disk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev Real Metric
namespace Radius

def time (z : ℂ) := Real.log ‖1 + z‖ - Real.log ‖1 - z‖
def jac (z : ℂ) := Real.log 2 - Real.log ‖1 + z‖ - Real.log ‖1 - z‖

theorem den (z : ↥D) : 1 - z.val ≠ 0 := by
  have h := mem_ball_zero_iff.mp z.property
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at h
  exact lt_irrefl _ h

theorem num (z : ↥D) : 1 + z.val ≠ 0 := by
  have h := mem_ball_zero_iff.mp z.property
  intro he
  have hz : z.val = -1 := by linear_combination he
  rw [hz,norm_neg,norm_one] at h
  exact lt_irrefl _ h

theorem clock_cont : Continuous (fun z : ↥D => time z.val) :=
  ((continuous_const.add continuous_subtype_val).norm.log
    (fun z => norm_ne_zero_iff.mpr (num z))).sub
    ((continuous_const.sub continuous_subtype_val).norm.log
      (fun z => norm_ne_zero_iff.mpr (den z)))

theorem jac_cont : Continuous (fun z : ↥D => jac z.val) :=
  (continuous_const.sub ((continuous_const.add continuous_subtype_val).norm.log
    (fun z => norm_ne_zero_iff.mpr (num z)))).sub
    ((continuous_const.sub continuous_subtype_val).norm.log
      (fun z => norm_ne_zero_iff.mpr (den z)))

theorem cayley_clock (z : ↥D) :
    Real.log ‖CayleyKernel.f z.val‖ = time z.val := by
  rw [CayleyKernel.f,MobiusChart.cayley,norm_mul,Complex.norm_I,one_mul,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr (num z)) (norm_ne_zero_iff.mpr (den z))]
  rfl

theorem log_jac (z : ↥D) :
    Real.log ‖deriv CayleyKernel.f z.val / CayleyKernel.f z.val‖ = jac z.val := by
  have hz := mem_ball_zero_iff.mp z.property
  have hd : deriv CayleyKernel.f z.val ≠ 0 := by
    rw [(CayleyKernel.derivative hz).deriv]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero _ (den z))
  have hf : CayleyKernel.f z.val ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (div_ne_zero (num z) (den z))
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr hf),
    cayley_clock,(CayleyKernel.derivative hz).deriv,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_ofNat,mul_one,norm_pow,Real.log_div (by norm_num)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (den z))),Real.log_pow,jac,time]
  norm_num
  ring

theorem offset_eq (z : ↥D) : CayleyKernel.offset z.val = jac z.val - |time z.val| := by
  unfold CayleyKernel.offset jac time
  rcases le_total ‖1-z.val‖ ‖1+z.val‖ with h|h
  · rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (norm_pos_iff.mpr (den z)) h))]
    ring
  · rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr
      (Real.log_le_log (norm_pos_iff.mpr (num z)) h))]
    ring

theorem double_insertion (a : ℝ) (z : ↥D) :
    ModeChange.boundaryCharge a * jac z.val - drift a * |time z.val| =
      drift a * CayleyKernel.offset z.val + a * jac z.val := by
  rw [offset_eq,ModeChange.boundaryCharge,drift]
  ring

end Radius
end DiskDet.TripleAction.Strip
