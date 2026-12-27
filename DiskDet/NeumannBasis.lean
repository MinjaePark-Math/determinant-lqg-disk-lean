import DiskDet.NeumannDensity
import DiskDet.ModeOrtho
import DiskDet.FreeField

open MeasureTheory Metric Complex Set
open scoped RealInnerProductSpace ComplexConjugate ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

open InnerProductSpace HarmonicMass
open scoped InnerProductSpace

/-! # A Hilbert basis of the Neumann energy completion

The two families use disjoint copies of ℕ. Their enumeration matches the
two independent Gaussian sequences in the free field construction.
-/

abbrev Energy := ↥energySpace

instance complete_energy : CompleteSpace Energy :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def paired (B : SmoothBasis) : ℕ ⊕ ℕ → Energy
  | .inl i => ⟨(into (B.e i)).val, bulk_le (into (B.e i)).property⟩
  | .inr j => ⟨factor • modeGrad j, energySpace.smul_mem _ (smooth_mem _)⟩

theorem paired_ortho (B : SmoothBasis) : Orthonormal ℝ (paired B) := by
  rw [orthonormal_iff_ite]
  rintro (i | i) (j | j)
  · simpa only [Function.comp_apply, Sum.inl.injEq] using
      (orthonormal_iff_ite.mp B.ortho i j)
  · simpa only [reduceCtorEq, if_false] using mode_bulk j (into (B.e i))
  · rw [real_inner_comm]
    simpa only [reduceCtorEq, if_false] using mode_bulk i (into (B.e j))
  · simpa only [Sum.inr.injEq] using (orthonormal_iff_ite.mp mode_ortho i j)

theorem paired_total (B : SmoothBasis) :
    (Submodule.span ℝ (range (paired B)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  have he (j) : ⟪u, paired B j⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.subset_span (mem_range_self j))
  let A : Grad →L[ℝ] ℝ := innerSL ℝ (u.val : Grad)
  let C : H0 →L[ℝ] ℝ := A.comp G₀.topologicalClosure.subtypeL
  have ht : (⊤ : Submodule ℝ H0) ≤ LinearMap.ker C.toLinearMap := by
    rw [← B.total]
    apply Submodule.topologicalClosure_minimal _ _ (show IsClosed {v : H0 | C v = 0} from
      isClosed_eq C.continuous continuous_const)
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact he (.inl i)
  have hK : combined ≤ LinearMap.ker A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (show IsClosed {v : Grad | A v = 0} from
      isClosed_eq A.continuous continuous_const)
    apply sup_le
    · intro v hv
      exact ht (show (⟨v, G₀.le_topologicalClosure hv⟩ : H0) ∈ (⊤ : Submodule ℝ H0)
        from Submodule.mem_top)
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have hi : ⟪(u.val : Grad),factor • modeGrad i⟫_ℝ = 0 := he (.inr i)
      rw [real_inner_smul_right] at hi
      exact (mul_eq_zero.mp hi).resolve_left factor_pos.ne'
  change u = 0
  apply Subtype.ext
  exact no_residual u.val u.property ((combined.mem_orthogonal' _).mpr fun _ hv => hK hv)

/-- The Hilbert basis of compact bulk tests and pinned harmonic modes. -/
def basis (B : SmoothBasis) : HilbertBasis (ℕ ⊕ ℕ) ℝ Energy :=
  HilbertBasis.mkOfOrthogonalEqBot (paired_ortho B) (paired_total B)

theorem basis_eq (B : SmoothBasis) : ⇑(basis B) = paired B :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem basis_bulk (B : SmoothBasis) (i : ℕ) :
    (basis B (.inl i)).val = normalized (B.e i) := by rw [basis_eq]; rfl

theorem basis_harmonic (B : SmoothBasis) (j : ℕ) :
    (basis B (.inr j)).val = factor • modeGrad j := by rw [basis_eq]; rfl

end DiskDet.Sobolev.Neumann
