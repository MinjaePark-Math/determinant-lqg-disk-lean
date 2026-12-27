import DiskDet.DiskDivergence
import DiskDet.DirichletEnergy

/-! # Green's identity for a smooth conformal direction on the closed disk -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Complex InnerProductSpace Metric
open scoped Real

variable {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

theorem mean_add {A B : ℂ → ℝ} (ha : Continuous A) (hb : Continuous B) :
    boundaryMean (fun z => A z + B z) = boundaryMean A + boundaryMean B :=
  Real.circleAverage_add ha.continuousOn.circleIntegrable' hb.continuousOn.circleIntegrable'

theorem disk_int {A : ℂ → ℝ} (ha : Continuous A) : IntegrableOn A D :=
  (ha.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem smooth_partial (v : ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def productField (f g : ℂ → ℝ) (v z : ℂ) := f z * fderiv ℝ g z v

include hf hg in
theorem product_div (z v : ℂ) :
    fderiv ℝ (productField f g v) z v =
      fderiv ℝ f z v * fderiv ℝ g z v +
      f z * fderiv ℝ (fderiv ℝ g) z v v := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  change fderiv ℝ (f * fun z => fderiv ℝ g z v) z v = _
  rw [fderiv_mul (hf.differentiable (by simp) z) ((smooth_partial v hg).differentiable
    (by simp) z),fderiv_clm_apply (hd z) (differentiableAt_const (c := v))]
  simp
  ring

theorem normal_split (z : ℂ) :
    productField f g 1 z * z.re + productField f g I z * z.im =
      f z * fderiv ℝ g z z := by
  have he : z.re • (1:ℂ) + z.im • I = z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h := congrArg (fderiv ℝ g z) he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  unfold productField
  rw [← h]
  ring

include hf hg in
theorem disk_green :
    (∫ z in D, fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I) +
    (∫ z in D, f z * (Δ g) z) =
      2 * π * boundaryMean (fun z => f z * fderiv ℝ g z z) := by
  have hc (v) : ContDiff ℝ ∞ (productField f g v) := hf.mul (smooth_partial v hg)
  have hv (v) : Continuous (fun z => fderiv ℝ (productField f g v) z v) :=
    (smooth_partial v (hc v)).continuous
  have hl : Continuous (fun z => f z * (Δ g) z) := by
    have hd := (hg.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    have := hf.continuous
    fun_prop
  have hi := disk_int ((((smooth_partial 1 hf).continuous.mul (smooth_partial 1 hg).continuous)).add
    ((smooth_partial I hf).continuous.mul (smooth_partial I hg).continuous))
  have ha := (hc 1).continuous.mul continuous_re
  have hb := (hc I).continuous.mul continuous_im
  rw [← integral_add hi (disk_int hl)]
  have he : (fun z => f z * fderiv ℝ g z z) =
      (fun z => productField f g 1 z * z.re + productField f g I z * z.im) :=
    funext (fun z => (normal_split z).symm)
  rw [he,mean_add ha hb,mul_add]
  have h₁ := disk_divergence (hc 1) component_re
  have h₂ := disk_divergence (hc I) component_im
  simp only [reCLM_apply,imCLM_apply] at h₁ h₂
  rw [← h₁,← h₂,← integral_add (disk_int (hv 1)) (disk_int (hv I))]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp [product_div hf hg,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]
  ring

end DiskDet.Sobolev.Spectral

