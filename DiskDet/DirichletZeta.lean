import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.SpectralExpansion
import DiskDet.SpectralJensen
import DiskDet.SpectralPowers

/-! # The conformal disk zeta series on its original half-plane -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff Real
open FourierTrace
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.inverse_eq (i : ℕ) :
    (S.eigen i)⁻¹ = (2*π)⁻¹ * ‖weighted hσ (S.basis i)‖^2 := by
  have h := resolvent_form hσ (S.basis i) (S.basis i)
  rw [S.equation,real_inner_smul_left,real_inner_self_eq_norm_sq,S.basis.orthonormal.1 i,
    one_pow,mul_one,real_inner_self_eq_norm_sq] at h
  exact h

theorem System.negative_powers {p : ℝ} (hp : 1 < p) :
    Summable (fun i => (S.eigen i)^(-p)) := by
  obtain ⟨c,C,hC,hp',hb⟩ := weighted_coefficients hσ
  have hs := diagonal_powers hp hC S.basis.orthonormal c splitWeight splitWeight_pos
    (frequencies hp) hb (fun i => ‖weighted hσ (S.basis i)‖^2) (fun i => hp' _)
  apply (hs.mul_left (((2*π)⁻¹)^p)).congr
  intro i
  rw [← Real.mul_rpow (by positivity) (sq_nonneg _),← S.inverse_eq,
    Real.inv_rpow (S.pos i).le,Real.rpow_neg (S.pos i).le]

def System.zeta (s : ℂ) : ℂ := ∑' i, (S.eigen i : ℂ)^(-s)

theorem System.absolute {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i => ‖(S.eigen i : ℂ)^(-s)‖) := by
  apply (S.negative_powers hs).congr
  intro i
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (S.pos i),Complex.neg_re]

theorem System.series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun i => (S.eigen i : ℂ)^(-s)) (S.zeta s) :=
  (S.absolute hs).of_norm.hasSum

def zeta {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) := (system hσ).zeta

end DiskDet.Sobolev.Spectral

