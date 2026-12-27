import DiskDet.NormalizedCircle
import DiskDet.ModeChange

/-! # Distances to the three marked points from the derivative of the cubic -/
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

namespace Insert

theorem cubic {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (z : ℂ) :
    (z-1)*(z-ζ)*(z-ζ^2) = z^3-1 ∧
    (z-ζ)*(z-ζ^2) + (z-1)*(z-ζ^2) + (z-1)*(z-ζ) = 3*z^2 := by
  have hs : 1 + ζ + ζ^2 = 0 := by
    simpa using ModeChange.three_roots hζ 1
  constructor
  · linear_combination (z-z^2)*hs + (z-1)*hζ.pow_eq_one
  · linear_combination (1-2*z)*hs + hζ.pow_eq_one

theorem one_large {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hz : ‖z‖ = 1) :
    1 ≤ ‖(z-ζ)*(z-ζ^2)‖ ∨ 1 ≤ ‖(z-1)*(z-ζ^2)‖ ∨ 1 ≤ ‖(z-1)*(z-ζ)‖ := by
  have he : ‖(z-ζ)*(z-ζ^2) + (z-1)*(z-ζ^2) + (z-1)*(z-ζ)‖ = 3 := by
    rw [(cubic hζ z).2,norm_mul,norm_pow,hz]
    norm_num
  by_contra! h
  linarith [norm_add_le ((z-ζ)*(z-ζ^2) + (z-1)*(z-ζ^2)) ((z-1)*(z-ζ)),
    norm_add_le ((z-ζ)*(z-ζ^2)) ((z-1)*(z-ζ^2))]

theorem nearest {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hz : ‖z‖ = 1) :
    ‖z-1‖ ≤ ‖1-z^3‖ ∨ ‖z-ζ‖ ≤ ‖1-z^3‖ ∨ ‖z-ζ^2‖ ≤ ‖1-z^3‖ := by
  rw [norm_sub_rev (1 : ℂ),← (cubic hζ z).1]
  rcases one_large hζ hz with h|h|h
  · left
    rw [mul_assoc,norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) h
  · right; left
    rw [mul_comm (z-1) (z-ζ),mul_assoc,norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) h
  · right; right
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) h

theorem three_null {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (μ : Measure Boundary) [NoAtoms μ] :
    ∀ᵐ z ∂μ, 1 - z.val^3 ≠ 0 := by
  have one (v : ℂ) (hv : ‖v‖ = 1) : ∀ᵐ z ∂μ, z.val - v ≠ 0 := by
    have hne : ∀ᵐ z ∂μ, z ≠ (⟨v,hv⟩ : Boundary) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with z hz
    exact sub_ne_zero.mpr fun he => hz (Subtype.ext he)
  have h := hζ.norm'_eq_one (by decide)
  filter_upwards [one 1 norm_one,one ζ h,one (ζ^2) (by rw [norm_pow,h,one_pow])]
    with z h₁ h₂ h₃
  rw [← neg_sub,neg_ne_zero,← (cubic hζ z.val).1]
  exact mul_ne_zero (mul_ne_zero h₁ h₂) h₃

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

