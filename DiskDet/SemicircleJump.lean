import DiskDet.SemicircleDiameter

/-! # The normal derivative jump of the Cayley offset
Its density divided by 2π is exactly the angular measure in the
unit trace pairing. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open Real

def horizontal (y x : ℝ) := CayleyKernel.offset (x + Complex.I * (y:ℂ))

theorem horizontal_eq (y x : ℝ) :
    horizontal y x = log 2 - log ((1+|x|)^2 + y^2) := by
  let z : ℂ := x + Complex.I * (y:ℂ)
  have hm : ‖1-z‖^2 = (1-x)^2 + y^2 := by
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,z]
    ring
  have hp : ‖1+z‖^2 = (1+x)^2 + y^2 := by
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,z]
    ring
  have he : (max ‖1-z‖ ‖1+z‖)^2 = (1+|x|)^2 + y^2 := by
    rcases le_total x 0 with h|h
    · have hk : ‖1+z‖ ≤ ‖1-z‖ := le_of_sq_le_sq (by rw [hp,hm]; nlinarith) (norm_nonneg _)
      rw [max_eq_left hk,hm,abs_of_nonpos h,sub_eq_add_neg]
    have hk : ‖1-z‖ ≤ ‖1+z‖ := le_of_sq_le_sq (by rw [hp,hm]; nlinarith) (norm_nonneg _)
    rw [max_eq_right hk,hp,abs_of_nonneg h]
  rw [← he,log_pow]
  norm_num [horizontal,CayleyKernel.offset,z]

theorem branch_deriv (y b : ℝ) :
    HasDerivAt (fun x : ℝ => log 2 - log ((1+b*x)^2+y^2)) (-(2*b)/(1+y^2)) 0 := by
  have hd := (((((hasDerivAt_id' (0:ℝ)).const_mul b).const_add 1).pow 2).add_const
    (y^2)).log (by simp; positivity)
  convert hd.const_sub (log 2) using 1
  norm_num
  ring

theorem jump_eq (y : ℝ) :
    derivWithin (horizontal y) (Iic 0) 0 - derivWithin (horizontal y) (Ici 0) 0 =
      4 / (1+y^2) := by
  have hl : HasDerivWithinAt (horizontal y) (-(2*(-1))/(1+y^2)) (Iic 0) 0 := by
    refine (branch_deriv y (-1)).hasDerivWithinAt.congr ?_ (by simp [horizontal_eq])
    intro x hx
    rw [horizontal_eq,abs_of_nonpos (mem_Iic.mp hx),neg_one_mul]
  have hr : HasDerivWithinAt (horizontal y) (-(2*1)/(1+y^2)) (Ici 0) 0 := by
    refine (branch_deriv y 1).hasDerivWithinAt.congr ?_ (by simp [horizontal_eq])
    intro x hx
    rw [horizontal_eq,abs_of_nonneg (mem_Ici.mp hx),one_mul]
  rw [hl.derivWithin (uniqueDiffWithinAt_Iic _),hr.derivWithin (uniqueDiffWithinAt_Ici _)]
  ring

theorem jump_pairing (t : Test) :
    coefficient t (unitCorrection + unitShift • oneImage) =
      (2*π)⁻¹ * ∫ y in (-1:ℝ)..1, t.val (Complex.I * y) *
        (derivWithin (horizontal y) (Iic 0) 0 - derivWithin (horizontal y) (Ici 0) 0) := by
  rw [trace_diameter,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [jump_eq]
  field_simp
  norm_num


end DiskDet.Semicircle
end
