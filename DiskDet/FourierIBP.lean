import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! # Fourier coefficients of partial derivatives on the complex plane

The characters are those of a square with period 2 in each coordinate.
A smooth compactly supported function on the disk can be regarded as a test
on the plane. Both coefficients here use planar Lebesgue measure, without
a factor from normalizing Haar probability.
-/

open MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace DiskDet.FourierIBP

/-- Negative frequency character for the period-two square. -/
def char (n : Fin 2 → ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * ((n 0 : ℂ) * z.re + (n 1 : ℂ) * z.im))

def coeff (n : Fin 2 → ℤ) (f : ℂ → ℝ) : ℂ := ∫ z : ℂ, char n z * (f z : ℂ)

def phase (n : Fin 2 → ℤ) : ℂ →L[ℝ] ℂ :=
  (-Real.pi * Complex.I : ℂ) •
    ((n 0 : ℂ) • (Complex.ofRealCLM.comp Complex.reCLM) +
      (n 1 : ℂ) • (Complex.ofRealCLM.comp Complex.imCLM))

theorem phase_apply (n : Fin 2 → ℤ) (z : ℂ) :
    phase n z = -Real.pi * Complex.I * ((n 0 : ℂ) * z.re + (n 1 : ℂ) * z.im) := rfl

theorem char_smooth (n : Fin 2 → ℤ) : ContDiff ℝ ∞ (char n) :=
  (phase n).contDiff.cexp

theorem char_fderiv (n : Fin 2 → ℤ) (z v : ℂ) :
    fderiv ℝ (char n) z v = char n z * phase n v := by
  change fderiv ℝ (fun w => Complex.exp (phase n w)) z v = _
  rw [((phase n).hasFDerivAt.cexp).fderiv]
  rfl

/-- Integration by parts in any real direction. -/
theorem coeff_direction (n : Fin 2 → ℤ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : ℂ) :
    coeff n (fun z => fderiv ℝ f z v) = -phase n v * coeff n f := by
  have hd : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hg : Continuous (fun z => fderiv ℝ (char n) z v) :=
    ((char_smooth n).fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hchar := (char_smooth n).continuous
  have h : (∫ z : ℂ, f z • fderiv ℝ (char n) z v) =
      - ∫ z : ℂ, fderiv ℝ f z v • char n z := by
    apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    · exact (hd.smul hchar).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).smul_right
    · exact (hf.continuous.smul hg).integrable_of_hasCompactSupport hc.smul_right
    · exact (hf.continuous.smul hchar).integrable_of_hasCompactSupport hc.smul_right
    · exact hf.differentiable (by simp)
    · exact (char_smooth n).differentiable (by simp)
  have h' : coeff n (fun z => fderiv ℝ f z v) =
      ∫ z : ℂ, fderiv ℝ f z v • char n z := by
    unfold coeff
    simp_rw [Complex.real_smul, mul_comm (char n _) _]
  rw [h', ← neg_eq_iff_eq_neg.mpr h, coeff, ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [Complex.real_smul, char_fderiv]
    ring

theorem coeff_re (n : Fin 2 → ℤ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    coeff n (fun z => fderiv ℝ f z 1) = Real.pi * Complex.I * n 0 * coeff n f := by
  rw [coeff_direction n f hf hc, phase_apply]
  simp

theorem coeff_im (n : Fin 2 → ℤ) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    coeff n (fun z => fderiv ℝ f z Complex.I) = Real.pi * Complex.I * n 1 * coeff n f := by
  rw [coeff_direction n f hf hc, phase_apply]
  simp

end DiskDet.FourierIBP
