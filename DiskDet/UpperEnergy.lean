import DiskDet.UpperTests
import DiskDet.CurlFree

/-! Conformal pullback of square-integrable vector fields on the open
half-plane. Multiplication by the conjugate derivative is the real
transpose of the differential, hence the correct action on gradients. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000

open Sobolev.Neumann
open scoped ComplexConjugate InnerProductSpace

def down (v : ℂ → ℂ) (z : ℂ) := conj (deriv f z) * v (f z)

theorem grad_comp {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (F z)) (hF : ContDiffAt ℂ ∞ F z) :
    gradient (u ∘ F) z = conj (deriv F z) * gradient u (F z) := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient,toDual_symm_apply,fderiv_comp z hu
    ((hF.restrict_scalars ℝ).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    complex_deriv hF,show fderiv ℝ u (F z) (v * deriv F z) =
      ⟪gradient u (F z),v * deriv F z⟫_ℝ from toDual_symm_apply.symm]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem down_chart {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {z : ℂ} (hz : z ∈ D) :
    down (gradient (u ∘ chart)) z = gradient u z := by
  have he : (u ∘ chart) ∘ f =ᶠ[𝓝 z] u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    simp only [Function.comp_apply,left hy]
  have hc := ((smooth_chart (toHalf hz)).restrict_scalars ℝ).differentiableAt (by simp)
  rw [down,← grad_comp ((hu.differentiable (by simp) _).comp _ hc) (smooth_f hz)]
  unfold gradient
  rw [he.fderiv_eq]

theorem change_c (g : ℂ → ℂ) :
    (∫ w in H, g w) = ∫ z in D, (J f z : ℂ) * g (f z) := by
  have hd (z : ℂ) (hz : z ∈ D) : HasFDerivWithinAt f (fderiv ℝ f z) D z :=
    ((smooth_f hz).restrict_scalars ℝ).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn f D := fun _ hz _ hy e =>
    (left hz).symm.trans ((congrArg chart e).trans (left hy))
  rw [← image_f,integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hd hi]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  dsimp only
  rw [jac_det (smooth_f hz),J,abs_of_nonneg (sq_nonneg _),Complex.real_smul]

theorem down_pair (u v : ℂ → ℂ) :
    (∫ w in H, v w * conj (u w)) = ∫ z in D, down v z * conj (down u z) := by
  rw [change_c]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  dsimp only [down]
  rw [J_eq (smooth_f hz),Complex.sq_norm,← Complex.mul_conj,map_mul,starRingEnd_self_apply]
  ring

theorem down_meas {v : ℂ → ℂ} (hv : Measurable v) : Measurable (down v) := by
  have hf : Measurable f := by unfold f CayleyKernel.f MobiusChart.cayley; fun_prop
  exact (continuous_conj.measurable.comp (measurable_deriv f)).mul (hv.comp hf)

theorem down_norm (v : ℂ → ℂ) {z : ℂ} (hz : z ∈ D) :
    ‖down v z‖^2 = |(fderiv ℝ f z).det| • ‖v (f z)‖^2 := by
  rw [jac_det (smooth_f hz),J_eq (smooth_f hz),abs_of_nonneg (sq_nonneg _),down,
    norm_mul,norm_conj,mul_pow,smul_eq_mul]

theorem down_mem_iff {v : ℂ → ℂ} (hv : Measurable v) :
    MemLp v 2 (volume.restrict H) ↔ MemLp (down v) 2 (volume.restrict D) := by
  have hd (z : ℂ) (hz : z ∈ D) : HasFDerivWithinAt f (fderiv ℝ f z) D z :=
    ((smooth_f hz).restrict_scalars ℝ).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn f D := fun _ hz _ hy e =>
    (left hz).symm.trans ((congrArg chart e).trans (left hy))
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball hd hi (fun w => ‖v w‖^2)
  rw [image_f] at e
  have he : (fun z => ‖down v z‖ ^ 2) =ᵐ[volume.restrict D]
      (fun z => |(fderiv ℝ f z).det| • ‖v (f z)‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact down_norm v hz
  refine (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).trans ?_
  refine Iff.trans e ?_
  exact (integrable_congr he).symm.trans
    (memLp_two_iff_integrable_sq_norm (down_meas hv).aestronglyMeasurable).symm

end DiskDet.Upper
