import DiskDet.SobolevDisk
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smooth gradients have zero distributional curl on the open disk. -/

open MeasureTheory Complex Set Metric InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace

namespace DiskDet.Sobolev.Neumann
noncomputable section

theorem gradient_complex (f : ℂ → ℝ) (z : ℂ) :
    gradient f z = (fderiv ℝ f z 1 : ℂ) + I * (fderiv ℝ f z I : ℂ) := by
  have hi (v : ℂ) : fderiv ℝ f z v = ⟪gradient f z, v⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply).symm
  rw [hi 1, hi I]
  apply Complex.ext <;> simp [Complex.mul_re]

private abbrev partialD (v : ℂ) (f : ℂ → ℝ) (z : ℂ) := fderiv ℝ f z v

private theorem partial_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (partialD v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem cross_integrable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (t : Test) (v w : ℂ) :
    Integrable (fun z => partialD v f z * partialD w t.val z) :=
  ((partial_smooth hf v).continuous.mul (partial_smooth (smooth t) w).continuous
    ).integrable_of_hasCompactSupport ((compact t).fderiv_apply ℝ w).mul_left

private theorem cross_ibp {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (t : Test) (v w : ℂ) :
    (∫ z in D, partialD v f z * partialD w t.val z) =
      -(∫ z, fderiv ℝ (fderiv ℝ f) z w v * t.val z) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hp (z : ℂ) : partialD w (partialD v f) z = fderiv ℝ (fderiv ℝ f) z w v := by
      have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      unfold partialD
      rw [fderiv_clm_apply (hd z) (differentiableAt_const (c := v))]
      simp
    simp_rw [← hp]
    have h₁ := partial_smooth hf v
    have h₂ := partial_smooth h₁ w
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact (h₂.continuous.mul (smooth t).continuous).integrable_of_hasCompactSupport
        (compact t).mul_left
    · exact cross_integrable hf t v w
    · exact (h₁.continuous.mul (smooth t).continuous).integrable_of_hasCompactSupport
        (compact t).mul_left
    · exact h₁.differentiable (by simp)
    · exact (smooth t).differentiable (by simp)
  · intro z hz
    simp [partialD, fderiv_of_notMem_tsupport ℝ (fun hs => hz (inside t hs))]

/-- The imaginary part tests the curl of a smooth gradient against a compactly
supported function. Integration by parts recovers the difference of the mixed partials. -/
theorem curl_of_gradient (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (t : Test) :
    (∫ z in D, gradient f z * conj (gradient t.val z)).im = 0 := by
  have hc {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (gradient g) :=
    (toDual ℝ ℂ).symm.continuous.comp (hg.continuous_fderiv (by simp))
  have hi : IntegrableOn (fun z => gradient f z * conj (gradient t.val z)) D := by
    have h := (hc hf).mul (Complex.continuous_conj.comp (hc (smooth t)))
    exact (h.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have he := integral_im hi
  simp only [RCLike.im_to_complex] at he
  have heq (z : ℂ) : (gradient f z * conj (gradient t.val z)).im =
      partialD I f z * partialD 1 t.val z - partialD 1 f z * partialD I t.val z := by
    rw [gradient_complex, gradient_complex]
    simp [partialD, Complex.mul_im, Complex.mul_re]
    ring
  rw [← he]
  simp_rw [heq]
  rw [integral_sub (cross_integrable hf t I 1).integrableOn
    (cross_integrable hf t 1 I).integrableOn, cross_ibp hf, cross_ibp hf, sub_eq_zero]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [(hf.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq 1 I]

end
end DiskDet.Sobolev.Neumann

