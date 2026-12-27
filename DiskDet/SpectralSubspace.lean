import DiskDet.DirichletZeta

/-! # The Dirichlet Rayleigh inequality on a finite spectral subspace -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace
open scoped RealInnerProductSpace Real

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

def System.vector (s : Finset ℕ) (g : s → ℝ) : H0 :=
  ∑ i : s, g i • S.basis i

theorem System.vector_norm (s : Finset ℕ) (g : s → ℝ) :
    ‖S.vector s g‖^2 = ∑ i : s, (g i)^2 := by
  have ho := S.basis.orthonormal.comp (fun i : s => (i : ℕ)) Subtype.val_injective
  rw [← real_inner_self_eq_norm_sq]
  simpa [System.vector,Function.comp_def,sq] using ho.inner_sum g g Finset.univ

theorem System.rayleigh {L : ℝ} (s : Finset ℕ) (hl : ∀ i ∈ s, S.eigen i ≤ L)
    (g : s → ℝ) :
    2*π * ‖S.vector s g‖^2 ≤ L * ‖weighted hσ (S.vector s g)‖^2 := by
  have ho := S.basis.orthonormal.comp (fun i : s => (i : ℕ)) Subtype.val_injective
  let r := fun i : s => g i * (S.eigen i)⁻¹
  have he : resolvent hσ (S.vector s g) = S.vector s r := by
    simp only [System.vector,map_sum,map_smul,S.equation,smul_smul,r]
  have hd := resolvent_form hσ (S.vector s g) (S.vector s g)
  rw [he,real_inner_self_eq_norm_sq] at hd
  have hi : ⟪S.vector s r,S.vector s g⟫ = ∑ i : s, r i * g i := by
    simpa [System.vector,Function.comp_def] using ho.inner_sum r g Finset.univ
  rw [hi] at hd
  have h₁ : ‖S.vector s g‖^2 ≤ L * ∑ i : s, r i * g i := by
    rw [S.vector_norm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp := S.pos i
    unfold r
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (hl i i.property) (sq_nonneg (g i))]
  rw [hd] at h₁
  field_simp at h₁
  linarith

theorem omitted_frequencies {x : H0} {c : Index → H0 →ₗ[ℝ] ℝ} {C M d : ℝ}
    (hp : HasSum (fun k => (c k x)^2) d)
    (hb : ∀ t : Finset Index, (∑ k ∈ t, splitWeight k * (c k x)^2) ≤ C * ‖x‖^2)
    (hz : ∀ k, splitWeight k ≤ M → c k x = 0) :
    M * d ≤ C * ‖x‖^2 := by
  apply le_of_tendsto' (hp.mul_left M)
  intro t
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hb t)
  by_cases h : splitWeight k ≤ M
  · simp [hz k h]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg _)

end DiskDet.Sobolev.Spectral

