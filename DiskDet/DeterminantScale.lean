import DiskDet.ZetaDerivative
import DiskDet.SpectralScale

/-! # Spectral normalization and the constant Weyl shift -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {S : System hσ}
namespace System.Numerator

variable (N : S.Numerator) (c : ℝ)

def shift : (S.shift c).Numerator where
  fn s := Complex.exp (2*c*s) * N.fn s
  regular := by
    intro s hs
    exact ((analyticAt_const.mul analyticAt_id).cexp).mul (N.regular s hs)
  agrees s hs := by
    rw [System.zeta_shift c S hs,N.agrees s hs]
    ring

theorem shift_continuation (s : ℂ) :
    (N.shift c).continuation s = Complex.exp (2*c*s) * N.continuation s := by
  simp only [continuation,shift,mul_div_assoc]

theorem shift_deriv : deriv (N.shift c).continuation 0 =
    2*c*N.continuation 0 + deriv N.continuation 0 := by
  have hd := (((hasDerivAt_id' (0 : ℂ)).const_mul (2*(c:ℂ))).cexp).mul
    N.at_zero.differentiableAt.hasDerivAt
  rw [show (N.shift c).continuation = (fun s => Complex.exp (2*c*s) * N.continuation s)
    from funext (N.shift_continuation c)]
  refine hd.deriv.trans ?_
  simp

/-- The complex spectral determinant before proving the reality of its logarithm. -/
def determinant : ℂ := Complex.exp (-deriv N.continuation 0)

theorem determinant_unique {T : System hσ} (M : T.Numerator) :
    N.determinant = M.determinant := by
  rw [determinant,determinant,N.deriv_unique M]

theorem ratio_shift :
    (N.shift c).determinant / N.determinant = Complex.exp (-(2*c*N.continuation 0)) := by
  rw [determinant,determinant,shift_deriv,neg_add,Complex.exp_add,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

end System.Numerator

theorem System.determinant_real {P : Coeff} (h : S.Expansion P) :
    (System.numerator h).determinant = (Real.exp (-S.finitePart P) : ℂ) := by
  rw [System.Numerator.determinant,System.deriv_real h,Complex.ofReal_exp,Complex.ofReal_neg]

theorem System.shift_one_sixth (c : ℝ) {P : Coeff} (h : S.Expansion P)
    (hv : P.value = 1/6) :
    ((System.numerator h).shift c).determinant / (System.numerator h).determinant =
      (Real.exp (-c/3) : ℂ) := by
  rw [System.Numerator.ratio_shift,System.zeta_zero h,hv,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

end DiskDet.Sobolev.Spectral

