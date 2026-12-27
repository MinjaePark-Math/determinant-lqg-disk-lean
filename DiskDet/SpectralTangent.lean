import DiskDet.DirichletZeta

/-! # Supporting affine estimates for changing Dirichlet masses -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped RealInnerProductSpace
variable {σ τ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {hτ : ContDiff ℝ ∞ τ}
  (S : System hσ) (T : System hτ)

theorem tangent_power {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hy : 0 < y) :
    x^p * (1 + p * (y / x - 1)) ≤ y^p := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y / x - 1 by linarith [div_pos hy hx]) hp.le
  rw [add_sub_cancel] at h
  apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le p)).trans_eq
  rw [← Real.mul_rpow hx.le (div_pos hy hx).le,mul_div_cancel₀ _ hx.ne']

theorem System.row_mass (u : H0) :
    HasSum (fun j => ⟪u,T.basis j⟫^2 * (T.eigen j)⁻¹) ⟪resolvent hτ u,u⟫ := by
  have h := T.basis.hasSum_inner_mul_inner (resolvent hτ u) u
  refine h.congr_fun fun j => ?_
  have eq : ⟪resolvent hτ u,T.basis j⟫ = ⟪u,resolvent hτ (T.basis j)⟫ := symmetric hτ _ _
  rw [eq,T.equation,real_inner_smul_right,real_inner_comm u (T.basis j)]
  ring

theorem System.overlap_across (i : ℕ) :
    HasSum (fun j => ⟪S.basis i,T.basis j⟫^2) 1 := by
  have h := T.basis.hasSum_inner_mul_inner (S.basis i) (S.basis i)
  rw [real_inner_self_eq_norm_sq,S.basis.orthonormal.1,one_pow] at h
  refine h.congr_fun fun j => ?_
  rw [real_inner_comm (T.basis j),sq]

theorem System.rows {p : ℝ} (hp : 1 < p) :
    HasSum (fun i => ∑' j, ⟪S.basis i,T.basis j⟫^2 * (T.eigen j)^(-p))
      (∑' j, (T.eigen j)^(-p)) ∧
    ∀ i, Summable (fun j => ⟪S.basis i,T.basis j⟫^2 * (T.eigen j)^(-p)) := by
  let a (i j : ℕ) := ⟪S.basis i,T.basis j⟫^2 * (T.eigen j)^(-p)
  have hc (j) : HasSum (fun i => a i j) ((T.eigen j)^(-p)) := by
    have h := (T.overlap_across S j).mul_right ((T.eigen j)^(-p))
    rw [one_mul] at h
    refine h.congr_fun fun i => ?_
    unfold a
    rw [real_inner_comm (S.basis i)]
  have h : Summable (Function.uncurry (fun j i => a i j)) := by
    apply (summable_prod_of_nonneg ?_).mpr
    · exact ⟨fun j => (hc j).summable,(T.negative_powers hp).congr fun j => (hc j).tsum_eq.symm⟩
    · intro v
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (T.pos v.1).le _)
  have ht : Summable (Function.uncurry a) := h.prod_symm
  have he := ht.tsum_comm
  change (∑' j, ∑' i, a i j) = _ at he
  simp_rw [(hc _).tsum_eq] at he
  have hr :=
    ((summable_prod_of_nonneg (f := Function.uncurry a)
      (fun v => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (T.pos v.2).le _))).mp ht)
  refine ⟨?_,hr.1⟩
  rw [he]
  exact hr.2.hasSum

end DiskDet.Sobolev.Spectral

