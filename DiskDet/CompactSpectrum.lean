import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.CompactEigenvector

/-! # Diagonalization of a compact strictly positive symmetric operator -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hs : T.toLinearMap.IsSymmetric)
    (hp : ∀ x : H, x ≠ 0 → 0 < ⟪T x,x⟫) {V : Submodule ℝ H}
    (hi : ∀ x ∈ V, T x ∈ V)

open Module.End

theorem invariant_span {ι : Type} {u : ι → H} {r : ι → ℝ}
    (hs : T.toLinearMap.IsSymmetric) (he : ∀ i, T (u i) = r i • u i)
    (x : H) (hx : x ∈ (Submodule.span ℝ (range u))ᗮ) :
    T x ∈ (Submodule.span ℝ (range u))ᗮ := by
  have hker : Submodule.span ℝ (range u) ≤ LinearMap.ker (innerSL ℝ (T x)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ⟪T x,u i⟫ = 0
    have h : ⟪T x,u i⟫ = ⟪x,T (u i)⟫ := hs x (u i)
    rw [h,he,real_inner_smul_right,(Submodule.mem_orthogonal' _ _).mp hx _
      (Submodule.subset_span (mem_range_self i)),mul_zero]
  exact (Submodule.mem_orthogonal' _ _).mpr fun y hy => hker hy

def eig (T : H →L[ℝ] H) (r : ℝ) := eigenspace T.toLinearMap r

theorem closed_eig (T : H →L[ℝ] H) (r : ℝ) : IsClosed (eig T r : Set H) := by
  have h : (eig T r : Set H) = {x | T x = r • x} := by
    ext x
    exact mem_eigenspace_iff
  rw [h]
  exact isClosed_eq T.continuous (continuous_const.smul continuous_id)

theorem orthogonal_eigenbasis {J : ℝ → Type} (b : ∀ r, HilbertBasis (J r) ℝ (eig T r))
    (x : H) (r : ℝ) (he : T x = r • x)
    (ho : ∀ i, ⟪(b r i : H),x⟫ = 0) : x = 0 := by
  let v : eig T r := ⟨x,mem_eigenspace_iff.mpr he⟩
  have hv : v = 0 := by
    apply (b r).repr.injective
    ext i
    rw [map_zero,HilbertBasis.repr_apply_apply]
    exact ho i
  exact congrArg Subtype.val hv

include hs hp in
theorem diagonalize [CompleteSpace H] (hk : IsCompactOperator T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H) (r : ι → ℝ),
      (∀ i, 0 < r i) ∧ ∀ i, T (b i) = r i • b i := by
  classical
  letI (r : ℝ) : CompleteSpace (eig T r) := (closed_eig T r).isComplete.completeSpace_coe
  choose I b _ using (fun r : ℝ => exists_hilbertBasis ℝ (eig T r))
  let J := fun r => ↥(I r)
  let v : (Σ r, J r) → H := fun i => b i.1 i.2
  have hv : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun r => ⇑(b r)) (fun r => (b r).orthonormal)
  have he (i : Σ r, J r) : T (v i) = i.1 • v i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have hV : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    by_contra hn
    obtain ⟨r,x,_,hx,hne,hx'⟩ := eigenvector hs hp
      (invariant_span (r := Sigma.fst) hs he) hk hn (Submodule.isClosed_orthogonal _)
    apply hne
    apply orthogonal_eigenbasis (J := J) b x r hx'
    exact fun i => (Submodule.mem_orthogonal _ _).mp hx _
      (Submodule.subset_span (mem_range_self (f := v) ⟨r,i⟩))
  refine ⟨_,HilbertBasis.mkOfOrthogonalEqBot hv hV,Sigma.fst,?_,?_⟩
  · intro i
    have h := hp (v i) (hv.ne_zero i)
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hv.1 i,one_pow,mul_one] at h
    exact h
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact he

end DiskDet.Sobolev.Spectral

