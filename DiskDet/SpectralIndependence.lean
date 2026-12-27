import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.DirichletZeta

/-! # The trace of a summable function of the spectrum is intrinsic -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S T : System hσ)

theorem System.overlap (i : ℕ) :
    HasSum (fun j => ⟪S.basis i,T.basis j⟫^2) 1 := by
  have h := T.basis.hasSum_inner_mul_inner (S.basis i) (S.basis i)
  rw [real_inner_self_eq_norm_sq,S.basis.orthonormal.1,one_pow] at h
  refine h.congr_fun fun j => ?_
  rw [real_inner_comm (T.basis j),sq]

theorem System.matching (i j : ℕ) (h : ⟪S.basis i,T.basis j⟫ ≠ 0) :
    S.eigen i = T.eigen j := by
  have he : ⟪resolvent hσ (S.basis i),T.basis j⟫ = ⟪S.basis i,resolvent hσ (T.basis j)⟫ :=
    symmetric hσ _ _
  rw [S.equation,T.equation,real_inner_smul_left,real_inner_smul_right] at he
  exact inv_injective (mul_right_cancel₀ h he)

theorem System.trace_eq (f : ℝ → ℂ) (hf : Summable (fun i => ‖f (S.eigen i)‖)) :
    ∑' i, f (S.eigen i) = ∑' j, f (T.eigen j) := by
  let a (i j : ℕ) : ℂ := f (S.eigen i) * (↑(⟪S.basis i,T.basis j⟫^2) : ℂ)
  have hr (i : ℕ) : HasSum (fun j => ‖a i j‖) ‖f (S.eigen i)‖ := by
    have h := (S.overlap T i).mul_left ‖f (S.eigen i)‖
    rw [mul_one] at h
    refine h.congr_fun fun j => ?_
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hp : Summable (Function.uncurry a) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun i => (hr i).summable,hf.congr fun i => (hr i).tsum_eq.symm⟩
  calc
    _ = ∑' i, ∑' j, a i j := by
      apply tsum_congr
      intro i
      simp only [a,tsum_mul_left,← Complex.ofReal_tsum,(S.overlap T i).tsum_eq,
        Complex.ofReal_one,mul_one]
    _ = ∑' j, ∑' i, a i j := hp.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro j
      have e (i : ℕ) : a i j = f (T.eigen j) * (↑(⟪T.basis j,S.basis i⟫^2) : ℂ) := by
        unfold a
        rw [real_inner_comm (S.basis i) (T.basis j)]
        by_cases h : ⟪S.basis i,T.basis j⟫ = 0
        · simp [h]
        rw [S.matching T i j h]
      simp only [e,tsum_mul_left,← Complex.ofReal_tsum,(T.overlap S j).tsum_eq,
        Complex.ofReal_one,mul_one]

theorem System.zeta_eq {s : ℂ} (hs : 1 < s.re) : S.zeta s = T.zeta s :=
  S.trace_eq T (fun x => (x : ℂ)^(-s)) (S.absolute hs)

end DiskDet.Sobolev.Spectral

