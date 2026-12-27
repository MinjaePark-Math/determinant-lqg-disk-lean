import DiskDet.UpperModes

/-! Orthonormality and totality for the half-plane energy.
Test the orthogonal complement among all measurable square-integrable
vector fields having zero weak curl on the open half-plane. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000

open Sobolev.Neumann
open scoped ComplexConjugate InnerProductSpace

variable (B : SmoothBasis)

def diskMode : ℕ ⊕ ℕ → ℂ → ℝ
  | .inl i => (B.e i).val
  | .inr j => HarmonicMass.mode j

def basisH (i : ℕ ⊕ ℕ) := normalize (diskMode B i)

theorem mode_smooth (i : ℕ ⊕ ℕ) : ContDiff ℝ ∞ (diskMode B i) := by
  cases i with
  | inl i => exact smooth (B.e i)
  | inr j => exact HarmonicMoments.harmonic_smooth j

theorem mode_normalized (i : ℕ ⊕ ℕ) : avg 0 1 (basisH B i) = 0 := by
  apply normalize_zero
  cases i with
  | inl i => exact trace_good 0 one_pos (B.e i)
  | inr j => exact mode_good 0 one_pos j

theorem mode_square (i : ℕ ⊕ ℕ) : square (gradient (basisH B i)) :=
  normalized_square (mode_smooth B i)

theorem mode_curl (i : ℕ ⊕ ℕ) : irrotational (gradient (basisH B i)) :=
  normalized_curl (mode_smooth B i)

theorem mode_disk (i : ℕ ⊕ ℕ) :
    (paired B i).val = factor • diskGrad (diskMode B i) (mode_smooth B i) := by
  cases i with
  | inl i =>
    change factor • gradients (B.e i) = factor • diskGrad (B.e i).val (smooth (B.e i))
    rw [diskGrad_test]
  | inr j => rfl

def pairingH (g : ℂ → ℝ) (v : ℂ → ℂ) :=
  (2 * Real.pi)⁻¹ * (∫ w in H, v w * conj (gradient g w)).re

theorem factor_square : factor ^ 2 = (2 * Real.pi)⁻¹ := by
  rw [factor,inv_pow,Real.sq_sqrt (by positivity)]

theorem mode_pair (i : ℕ ⊕ ℕ) {v : ℂ → ℂ} (hv : square v) :
    pairingH (basisH B i) v = factor * ⟪(paired B i).val,rep hv⟫_ℝ := by
  rw [pairingH,basisH,normalize_grad,← rep_inner hv _ (mode_smooth B i),
    grad_inner_re,mode_disk,real_inner_smul_left,← factor_square]
  ring

theorem mode_orthonormal (i j : ℕ ⊕ ℕ) :
    pairingH (basisH B i) (gradient (basisH B j)) = if i = j then 1 else 0 := by
  rw [mode_pair B i (mode_square B j),← real_inner_smul_right]
  have he : factor • rep (mode_square B j) = (paired B j).val := by
    rw [mode_disk,← normalized_rep (mode_smooth B j)]
  rw [he]
  exact orthonormal_iff_ite.mp (paired_ortho B) i j

/-- No restriction to the closure of a preselected family of gradients:
the orthogonal residual vanishes for every L² curl-free field on H. -/
theorem mode_total {v : ℂ → ℂ} (hv : square v) (hc : irrotational v)
    (ho : ∀ i, pairingH (basisH B i) v = 0) : v =ᵐ[volume.restrict H] 0 := by
  let x : Energy := ⟨rep hv,rep_energy hv hc⟩
  have hx : x ∈ (Submodule.span ℝ (range (paired B)))ᗮ := by
    have he : Submodule.span ℝ (range (paired B)) ≤ LinearMap.ker (innerSL ℝ x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪x,paired B i⟫_ℝ = 0
      rw [real_inner_comm]
      exact (mul_eq_zero.mp ((mode_pair B i hv).symm.trans (ho i))).resolve_left factor_pos.ne'
    exact (Submodule.mem_orthogonal' _ _).mpr fun _ h => he h
  rw [paired_total,Submodule.mem_bot] at hx
  exact rep_zero hv (congrArg Subtype.val hx)

end DiskDet.Upper
