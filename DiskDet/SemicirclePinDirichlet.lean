import DiskDet.SemicirclePinHarmonic

/-! # The Dirichlet Green average on the pinning arc
Separate the reflected logarithm and compute the remaining potential
on the open disk, including on the arc itself. -/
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

open Real HarmonicKernel
open scoped ComplexConjugate

def zeroGreen (z w : ℂ) := log ‖1-z*conj w‖ - log ‖z-w‖
def pinD (z : ℂ) := avg 0 1 (zeroGreen z ∘ chart)

theorem avg_sub_good {x r : ℝ} {f g : ℂ → ℝ} (hf : Good x r f) (hg : Good x r g) :
    avg x r (fun z => f z - g z) = avg x r f - avg x r g := by
  rw [avg,intervalIntegral.integral_sub hf hg,mul_sub]
  rfl

theorem pinD_eq {z : ℂ} (hz : ‖z‖ < 1) :
    pinD z = CayleyKernel.offset z + avg 0 1 correction - pinK 0 1 z := by
  have hp : Good 0 1 (CayleyKernel.pinned (CayleyKernel.f z)) := by
    rw [pinned_eq]
    exact ((good_singular _ _ _).add (good_const _ _ _)).add (good_cont pin_cont _ _)
  have hi : pinD z = avg 0 1 (fun w =>
      CayleyKernel.pinned (CayleyKernel.f z) w + CayleyKernel.offset z + correction w -
        test (pointL2 z) w) := by
    rw [pinD,avg,avg,intervalIntegral.integral_of_le pi_pos.le,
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
    rw [Function.comp_apply,zeroGreen,test,pointL2_inner hz (chart_lt hw),K,h]
    ring
  have h₁ := hp.add (good_const 0 1 (CayleyKernel.offset z))
  have h₂ := good_cont correction_cont 0 1
  rw [hi,avg_sub_good (h₁.add h₂) (good_test _ _ one_pos),test_avg _ _ one_pos,
    pinK_inner _ one_pos hz,avg_add h₁ h₂,avg_add hp (good_const _ _ _),
    unit_semicircle,avg_const,zero_add]

theorem pinD_energy :
    avg 0 1 (pinD ∘ chart) = pinEnergy - ‖meanVector 0 1‖^2 := by
  have he : avg 0 1 (pinD ∘ chart) = avg 0 1 (fun w =>
      correction w + avg 0 1 correction - test (meanVector 0 1) w) := by
    apply arc_congr_open
    intro θ hθ
    have hz := chart_lt (arch_pos 0 one_pos hθ)
    rw [Function.comp_apply,pinD_eq hz,unit_offset hθ,pinK_inner _ one_pos hz,
      test,real_inner_comm]
  have h := good_cont correction_cont 0 1
  rw [he,avg_sub_good (h.add (good_const _ _ _)) (good_test _ _ one_pos),
    avg_add h (good_const _ _ _),avg_const,test_avg _ _ one_pos,
    real_inner_self_eq_norm_sq,pinEnergy_eq,two_mul]

theorem pinD_difference :
    ‖traceVector 0 one_pos‖^2 - avg 0 1 (pinD ∘ chart) = -2 * unitShift - pinEnergy := by
  rw [pinD_energy,unitShift,← harmonic_mean_square 0 one_pos]
  ring


end DiskDet.Semicircle
end
