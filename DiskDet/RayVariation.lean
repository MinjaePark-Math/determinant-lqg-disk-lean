import DiskDet.SpectralTangent
import DiskDet.MassVariation

/-! # Affine support of the real zeta series along a smooth conformal ray -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped RealInnerProductSpace
variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {a b p : ℝ}
  (S : System (ray hf a)) (T : System (ray hf b))

def System.diagonal {a : ℝ} (S : System (ray hf a)) (i : ℕ) :=
  ⟪S.basis i,(direction hf).op (S.basis i)⟫

theorem System.row_support (hp : 1 < p) (i : ℕ) :
    (S.eigen i)^(-p) * (1 + p * (2*(b-a) * S.diagonal hf i)) ≤
      ∑' j, ⟪S.basis i,T.basis j⟫^2 * (T.eigen j)^(-p) := by
  let x := (S.eigen i)⁻¹
  let y := ⟪resolvent (ray hf b) (S.basis i),S.basis i⟫
  have hx : 0 < x := inv_pos.mpr (S.pos i)
  have h := variation hf a b (S.basis i)
  rw [S.equation,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    S.basis.orthonormal.1,one_pow,mul_one] at h
  have ht : 2*(b-a)*S.diagonal hf i ≤ y / x - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hx]
    unfold y x System.diagonal
    linarith
  have hr := S.overlap_across T i
  have hm := T.row_mass (S.basis i)
  have hsum := (hr.add (((hm.div_const x).sub hr).mul_left p)).mul_left (x^p)
  rw [Real.rpow_neg (S.pos i).le,← Real.inv_rpow (S.pos i).le]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ p)))
    (Real.rpow_nonneg hx.le p))
  apply hasSum_le _ hsum ((S.rows T hp).2 i).hasSum
  intro j
  have hpow := tangent_power hp hx (inv_pos.mpr (T.pos j))
  rw [Real.rpow_neg (T.pos j).le,← Real.inv_rpow (T.pos j).le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
  exact le_of_eq (by ring)

theorem System.diagonal_bound (i : ℕ) : |S.diagonal hf i| ≤ ‖(direction hf).op‖ := by
  have h := abs_real_inner_le_norm (S.basis i) ((direction hf).op (S.basis i))
  rw [S.basis.orthonormal.1,one_mul] at h
  refine h.trans ?_
  simpa only [S.basis.orthonormal.1,mul_one] using (direction hf).op.le_opNorm (S.basis i)

theorem System.weighted_sum (hp : 1 < p) :
    Summable (fun i => (S.eigen i)^(-p) * S.diagonal hf i) := by
  apply Summable.of_norm_bounded ((S.negative_powers hp).mul_right ‖(direction hf).op‖)
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (S.pos i) _)]
  exact mul_le_mul_of_nonneg_left (S.diagonal_bound hf i) (Real.rpow_nonneg (S.pos i).le _)

def Z (p a : ℝ) := ∑' i, ((system (ray hf a)).eigen i)^(-p)

def insertion (p a : ℝ) := ∑' i, ((system (ray hf a)).eigen i)^(-p) *
  (system (ray hf a)).diagonal hf i

theorem supports (hp : 1 < p) (a b : ℝ) :
    Z hf p a + (b-a) * (2*p*insertion hf p a) ≤ Z hf p b := by
  let A := system (ray hf a)
  let B := system (ray hf b)
  have h := (A.negative_powers hp).hasSum.add
    (((A.weighted_sum hf hp).hasSum.mul_left (2*p)).mul_left (b-a))
  apply hasSum_le _ h (A.rows B hp).1
  intro i
  apply le_trans _ (A.row_support hf B hp i)
  exact le_of_eq (by ring)

end DiskDet.Sobolev.Spectral

