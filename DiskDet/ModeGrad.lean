import DiskDet.WeakCurl
import DiskDet.HarmonicMass

/-! The cosine and sine gradient probes recover the complex moments. -/

open MeasureTheory Complex
open scoped ComplexConjugate

namespace DiskDet.Sobolev.Neumann
open HarmonicMass

noncomputable section

private def slope (n : ℕ) : ℝ := Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ)

private theorem direction (n : ℕ) (P : ℂ →L[ℝ] ℝ) (z v : ℂ) :
    fderiv ℝ (fun w => Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)) * P (w^(n + 1))) z v =
      slope n * P (z^n * v) := by
  have hp := hasFDerivAt_pow (𝕜 := ℝ) (x := z) (n + 1)
  have hd := (P.hasFDerivAt.comp z hp).const_smul (Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)))
  change fderiv ℝ (Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)) • (P ∘ (fun w : ℂ => w^(n + 1)))) z v = _
  rw [hd.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
    smul_mul_assoc, map_nsmul, nsmul_eq_mul, Nat.add_sub_cancel]
  exact (mul_assoc _ _ _).symm

private theorem cosine (n : ℕ) (z : ℂ) :
    conj (gradient (mode (2*n)) z) = slope n * z^n := by
  have he : mode (2*n) =
      fun w => Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)) * reCLM (w^(n+1)) := by
    funext w
    simp [mode, show 2*n / 2 = n by omega, show 2*n % 2 = 0 by omega]
  rw [he, gradient_complex, direction, direction]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -map_pow]

private theorem sine (n : ℕ) (z : ℂ) :
    conj (gradient (mode (2*n+1)) z) = slope n * (-I * z^n) := by
  have he : mode (2*n+1) =
      fun w => Real.sqrt (2 / ((n + 1 : ℕ) : ℝ)) * imCLM (w^(n+1)) := by
    funext w
    simp [mode, show (2*n+1) / 2 = n by omega, show (2*n+1) % 2 = 1 by omega]
  rw [he, gradient_complex, direction, direction]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, -map_pow]

/-- Each pair of real harmonic modes detects the two components of one complex moment. -/
theorem holomorphic_moments (g : ℂ → ℂ)
    (h : ∀ j : ℕ, (∫ z in D, g z * conj (gradient (mode j) z)).re = 0)
    (n : ℕ) : (∫ z in D, g z * z ^ n) = 0 := by
  have hs : slope n ≠ 0 := by unfold slope; positivity
  have hc := h (2*n)
  have hi := h (2*n+1)
  simp_rw [cosine, mul_left_comm (g _) (slope n : ℂ), integral_const_mul,
    Complex.re_ofReal_mul] at hc
  simp_rw [sine, mul_left_comm (g _) (slope n : ℂ), mul_left_comm (g _) (-I),
    integral_const_mul, Complex.re_ofReal_mul] at hi
  apply Complex.ext
  · exact (mul_eq_zero.mp hc).resolve_left hs
  · simpa [Complex.mul_re] using (mul_eq_zero.mp hi).resolve_left hs

end
end DiskDet.Sobolev.Neumann

