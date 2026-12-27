import DiskDet.ZetaContinuation
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! # Derivative at zero of the continued disk zeta function -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {S : System hσ} {P : Coeff}

theorem System.deriv_zero (h : S.Expansion P) :
    deriv (System.numerator h).continuation 0 =
      mellin (S.remainder P) 0 - P.area - 2 * P.rim + Real.eulerMascheroniConstant * P.value := by
  let f (s : ℂ) := mellin (S.remainder P) s + P.area / (s-1) + P.rim / (s-1/2)
  have hf : DifferentiableAt ℂ f 0 := by
    have hi : DifferentiableAt ℂ (fun z : ℂ => z) 0 := differentiableAt_id
    exact (((System.remainder_analytic h 0 strip_zero).differentiableAt).add
      (differentiableAt_const _ |>.div (hi.sub_const 1) (by norm_num))).add
      (differentiableAt_const _ |>.div (hi.sub_const (1/2)) (by norm_num))
  have hg : HasDerivAt (fun s : ℂ => Complex.Gamma (s+1)) (-Real.eulerMascheroniConstant : ℂ) 0 := by
    have hγ : HasDerivAt Complex.Gamma (-Real.eulerMascheroniConstant : ℂ) (0+1) := by
      rw [zero_add]
      exact Complex.hasDerivAt_Gamma_one
    simpa only [mul_one] using hγ.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).add_const 1)
  have hx := (((hasDerivAt_id' (0 : ℂ)).mul hf.hasDerivAt).add_const (P.value : ℂ)).div
    hg (by simp [Complex.Gamma_one])
  rw [(System.near_zero h).deriv_eq]
  refine hx.deriv.trans ?_
  simp [f,Complex.Gamma_one]
  ring

theorem power_real (a c : ℝ) (t : ℝ) (ht : 0 < t) :
    powerCut a c t = (↑(c * (Ioc 0 1).indicator (fun u : ℝ => u^a) t) : ℂ) := by
  by_cases hi : t ∈ Ioc (0 : ℝ) 1 <;> simp [powerCut,hi,Complex.ofReal_cpow ht.le]

def Coeff.realModel (P : Coeff) (t : ℝ) : ℝ :=
  P.area * (Ioc 0 1).indicator (fun u : ℝ => u^(-1 : ℝ)) t +
  P.rim * (Ioc 0 1).indicator (fun u : ℝ => u^(-(1/2) : ℝ)) t +
  P.value * (Ioc 0 1).indicator (fun u : ℝ => u^(0 : ℝ)) t

theorem Coeff.model_real (P : Coeff) {t : ℝ} (ht : 0 < t) : P.model t = P.realModel t := by
  unfold Coeff.realModel Coeff.model
  rw [Complex.ofReal_add,Complex.ofReal_add,← power_real _ _ _ ht,
    ← power_real _ _ _ ht,← power_real _ _ _ ht]
  push_cast
  rfl

def System.finitePart (S : System hσ) (P : Coeff) : ℝ :=
  (∫ t in Ioi (0 : ℝ), t⁻¹ * (S.heat t - P.realModel t)) -
    P.area - 2 * P.rim + Real.eulerMascheroniConstant * P.value

theorem System.deriv_real (h : S.Expansion P) :
    deriv (System.numerator h).continuation 0 = (S.finitePart P : ℂ) := by
  have e : mellin (S.remainder P) 0 =
      (↑(∫ t in Ioi (0 : ℝ), t⁻¹ * (S.heat t - P.realModel t)) : ℂ) := by
    unfold mellin
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
      (f := fun t => t⁻¹ * (S.heat t - P.realModel t)))
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [smul_eq_mul,zero_sub,Complex.cpow_neg,Complex.cpow_one,System.remainder,
      P.model_real ht,System.heatC]
    change _ = (↑(t⁻¹ * (S.heat t - P.realModel t)) : ℂ)
    rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub]
  rw [System.deriv_zero h,e,System.finitePart]
  push_cast
  rfl

end DiskDet.Sobolev.Spectral

