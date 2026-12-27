import DiskDet.WeakCurl
import DiskDet.MomentStep

/-! # Real and complex zero-trace tests for the disk

A complex Wirtinger derivative is the complex combination of the
conjugate gradients of its real and imaginary parts.
-/
open MeasureTheory Complex InnerProductSpace
open scoped ComplexConjugate ContDiff
noncomputable section
namespace DiskDet.Sobolev.Neumann

theorem dz_real_imag (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    dz f z = (conj (gradient (fun w => (f w).re) z) +
      I * conj (gradient (fun w => (f w).im) z)) / 2 := by
  have hd := (hf.differentiable (by simp) z).hasFDerivAt
  have hr : fderiv ℝ (fun w => (f w).re) z = reCLM.comp (fderiv ℝ f z) :=
    (reCLM.hasFDerivAt.comp z hd).fderiv
  have hi : fderiv ℝ (fun w => (f w).im) z = imCLM.comp (fderiv ℝ f z) :=
    (imCLM.hasFDerivAt.comp z hd).fderiv
  rw [dz, gradient_complex, gradient_complex, hr, hi]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A real smooth test identity on functions vanishing at the circle
extends to every smooth complex-valued function with the same trace. -/
theorem dz_test (g : ℂ → ℂ) (hg : MemLp g 2 (volume.restrict D))
    (h : ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → (∀ z : ℂ, ‖z‖ = 1 → u z = 0) →
      (∫ z in D, g z * conj (gradient u z)) = 0)
    (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    (∫ z in D, g z * dz f z) = 0 := by
  let u := fun z => (f z).re
  let v := fun z => (f z).im
  have hu : ContDiff ℝ ∞ u := reCLM.contDiff.comp hf
  have hv : ContDiff ℝ ∞ v := imCLM.contDiff.comp hf
  have h₁ := h u hu (fun z h => by simp [u, hz z h])
  have h₂ := h v hv (fun z h => by simp [v, hz z h])
  have hint {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℂ) :
      IntegrableOn (fun z => c * (g z * conj (gradient a z))) D := by
    have hc : Continuous (gradient a) :=
      (toDual ℝ ℂ).symm.continuous.comp (ha.continuous_fderiv (by simp))
    exact (hg.integrable_mul (disk_mem (Complex.continuous_conj.comp hc))).const_mul c
  have he (z : ℂ) : g z * dz f z =
      (1 / 2 : ℂ) * (g z * conj (gradient u z)) +
      (I / 2) * (g z * conj (gradient v z)) := by
    rw [dz_real_imag f hf]
    unfold u v
    ring
  simp_rw [he]
  rw [integral_add (hint hu _) (hint hv _), integral_const_mul, integral_const_mul,
    h₁, h₂, mul_zero, mul_zero, add_zero]

end DiskDet.Sobolev.Neumann

