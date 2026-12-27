import DiskDet.SemicirclePinCorrection

/-! # Centering the disk covariance on the Cayley semicircle
Both averages of the unpinned kernel are evaluated, including the integration
through a possible logarithmic singularity on the pinning arc. -/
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
open scoped ComplexConjugate

def diskGreen (z w : ℂ) := -log ‖z-w‖ - log ‖1-z*conj w‖
def pinPotential (z : ℂ) := avg 0 1 (fun w => diskGreen z (chart w))
def pinEnergy := avg 0 1 (pinPotential ∘ chart)

theorem unit_offset {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    CayleyKernel.offset (chart (circleMap ((0:ℝ):ℂ) 1 θ)) = correction (circleMap ((0:ℝ):ℂ) 1 θ) := by
  have hi := arch_pos 0 one_pos hθ
  rw [correction_offset hi]
  have hn : ‖circleMap ((0:ℝ):ℂ) 1 θ‖ = 1 := by simp [circleMap]
  rw [pin,hn,max_self,log_one,mul_zero,zero_add]

theorem pinPotential_eq {z : ℂ} (hz : ‖z‖ < 1) :
    pinPotential z = CayleyKernel.offset z + avg 0 1 correction := by
  have hp : Good 0 1 (CayleyKernel.pinned (CayleyKernel.f z)) := by
    rw [pinned_eq]
    exact ((good_singular _ _ _).add (good_const _ _ _)).add (good_cont pin_cont _ _)
  have hi : pinPotential z = avg 0 1 (fun w =>
      CayleyKernel.pinned (CayleyKernel.f z) w + CayleyKernel.offset z + correction w) := by
    rw [pinPotential,avg,avg,intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    apply congrArg (π⁻¹ * ·)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,arc_avoids 0 one_pos (CayleyKernel.f z)]
      with θ hθ hn
    have hw := arch_pos 0 one_pos hθ
    have hd : z ≠ chart (circleMap ((0:ℝ):ℂ) 1 θ) := fun e =>
      hn ((congrArg CayleyKernel.f e).trans (inverse_chart hw.le))
    have h := CayleyKernel.covariance hz (chart_lt hw) hd
    rw [inverse_chart hw.le,unit_offset hθ] at h
    unfold diskGreen
    linarith only [h]
  rw [hi,avg_add (hp.add (good_const _ _ _)) (good_cont correction_cont _ _),
    avg_add hp (good_const _ _ _),unit_semicircle,avg_const,zero_add]

theorem pinEnergy_eq : pinEnergy = 2 * avg 0 1 correction := by
  have h : pinEnergy = avg 0 1 (fun z => correction z + avg 0 1 correction) := by
    apply arc_congr_open
    intro θ hθ
    rw [Function.comp_apply,pinPotential_eq (chart_lt (arch_pos 0 one_pos hθ)),unit_offset hθ]
  rw [h,avg_add (good_cont correction_cont _ _) (good_const _ _ _),avg_const,two_mul]

theorem disk_repin {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : z ≠ w) :
    diskGreen z w - pinPotential z - pinPotential w + pinEnergy =
      CayleyKernel.pinned (CayleyKernel.f z) (CayleyKernel.f w) := by
  rw [pinPotential_eq hz,pinPotential_eq hw,pinEnergy_eq,diskGreen,
    CayleyKernel.covariance hz hw hne]
  ring

theorem offset_from_pin {z : ℂ} (hz : ‖z‖ < 1) :
    pinPotential z - pinEnergy / 2 = CayleyKernel.offset z := by
  rw [pinPotential_eq hz,pinEnergy_eq]
  ring


end DiskDet.Semicircle
end
