import DiskDet.DirichletZeta

/-! # Constant Weyl shifts of the disk spectrum and the zeta series -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped RealInnerProductSpace Real
variable {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) (c : ℝ)

include hσ in
theorem shifted : ContDiff ℝ ∞ (fun z => σ z + c) := hσ.add contDiff_const

theorem weighted_shift (u : H0) :
    weighted (shifted hσ c) u = Real.exp c • weighted hσ u := by
  have he : (fun x => (multiplier (shifted hσ c)).op x) =
      (fun x => Real.exp c • (multiplier hσ).op x) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    simp only [Function.comp_apply,Multiplier.op_into,← map_smul]
    apply congrArg into
    apply Subtype.ext
    funext z
    change Real.exp (σ z+c)*f.val z = Real.exp (σ z) * (Real.exp c * f.val z)
    rw [Real.exp_add]
    ring
  have heu : (multiplier (shifted hσ c)).op u = Real.exp c • (multiplier hσ).op u := congrFun he u
  rw [weighted,heu,map_smul]
  rfl

theorem resolvent_shift (u : H0) :
    resolvent (shifted hσ c) u = Real.exp (2*c) • resolvent hσ u := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left,resolvent_form,resolvent_form,weighted_shift hσ c,weighted_shift hσ c,
    real_inner_smul_left,real_inner_smul_right,two_mul c,Real.exp_add]
  ring

variable {hσ} (S : System hσ)

def System.shift : System (shifted hσ c) where
  basis := S.basis
  eigen i := Real.exp (-(2*c)) * S.eigen i
  pos i := mul_pos (Real.exp_pos _) (S.pos i)
  equation i := by
    rw [resolvent_shift hσ c,S.equation,smul_smul,Real.exp_neg,mul_inv,inv_inv]

theorem System.zeta_shift {s : ℂ} (hs : 1 < s.re) :
    (S.shift c).zeta s = Complex.exp (2*c*s) * S.zeta s := by
  apply ((S.shift c).series hs).unique
  refine ((S.series hs).mul_left (Complex.exp (2*c*s))).congr_fun fun i => ?_
  simp only [System.shift,Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (S.pos i).le]
  have hp := Real.exp_pos (-(2*c))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le,Real.log_exp]
  push_cast
  ring_nf

end DiskDet.Sobolev.Spectral

