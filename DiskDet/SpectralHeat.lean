import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.SpectralIndependence
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! # Heat trace and Mellin transform of the Dirichlet spectrum -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S T : System hσ)

def System.heat (t : ℝ) : ℝ := ∑' i, Real.exp (-S.eigen i * t)

theorem System.heat_bound {t : ℝ} (ht : 0 < t) (i : ℕ) :
    Real.exp (-S.eigen i * t) ≤ 2 / t^2 * ((S.eigen i)⁻¹)^2 := by
  have hp := S.pos i
  have h := Real.quadratic_le_exp_of_nonneg (mul_pos hp ht).le
  rw [neg_mul,Real.exp_neg,inv_le_comm₀ (by positivity) (by positivity)]
  field_simp
  rw [mul_comm t (S.eigen i)]
  nlinarith [mul_pos hp ht]

theorem System.heat_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun i => Real.exp (-S.eigen i * t)) (S.heat t) :=
  (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (S.heat_bound ht)
    (S.inverse_square.mul_left (2 / t^2))).hasSum

theorem System.heat_eq {t : ℝ} (ht : 0 < t) : S.heat t = T.heat t := by
  have hs : Summable (fun i => ‖(Real.exp (-S.eigen i * t) : ℂ)‖) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp] using (S.heat_series ht).summable
  apply Complex.ofReal_injective
  rw [System.heat,System.heat,Complex.ofReal_tsum,Complex.ofReal_tsum]
  exact S.trace_eq T (fun x => Real.exp (-x * t)) hs

def System.heatC (t : ℝ) : ℂ := S.heat t

theorem System.mellin_heat {s : ℂ} (hs : 1 < s.re) :
    mellin S.heatC s = Complex.Gamma s * S.zeta s := by
  have h := hasSum_mellin (F := S.heatC) (a := fun _ : ℕ => 1) (p := S.eigen)
    (fun i => Or.inr (S.pos i)) (show 0 < s.re by linarith)
    (by
      intro t ht
      simpa only [one_mul] using Complex.hasSum_ofReal.mpr (S.heat_series ht))
    (by
      apply (S.negative_powers hs).congr
      intro i
      rw [Real.rpow_neg (S.pos i).le,norm_one,one_div])
  apply h.unique
  simpa only [Complex.cpow_neg,mul_one,div_eq_mul_inv] using
    (S.series hs).mul_left (Complex.Gamma s)

end DiskDet.Sobolev.Spectral

