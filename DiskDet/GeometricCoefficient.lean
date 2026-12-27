import DiskDet.DiskGreen

/-! # The curvature and normal-derivative terms in the constant heat coefficient -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Complex InnerProductSpace
open scoped Real

/-- The candidate local constant term for insertion f at the metric exp(2af).
The first term uses the flat area density of Gaussian curvature, the next
uses geodesic curvature against boundary length, and the last uses the
outward normal. This definition makes no assertion about the heat kernel. -/
def curvatureTerm (f : ℂ → ℝ) (a : ℝ) : ℝ :=
  (∫ z in D, f z * (-a * (Δ f) z)) / (12*π) +
  boundaryMean (fun z => f z * (1 + a * fderiv ℝ f z z)) / 6 + fluxMean f / 4

theorem curvature_formula {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    curvatureTerm f a =
      a * (dirichlet f / 6) + boundaryMean f / 6 + fluxMean f / 4 := by
  let F (z : ℂ) := f z * fderiv ℝ f z z
  have hc : Continuous F :=
    hf.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_id)
  have ha : boundaryMean (fun z => f z * (1 + a * fderiv ℝ f z z)) =
      boundaryMean f + a * boundaryMean F := by
    have he : (fun z => f z * (1 + a * fderiv ℝ f z z)) = (f + a • F) := by
      funext z
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,F]
      ring
    rw [he,boundaryMean,Real.circleAverage_add hf.continuous.continuousOn.circleIntegrable'
      (show Continuous (a • F) from (show Continuous (fun _ : ℂ => a) from continuous_const).smul hc).continuousOn.circleIntegrable',Real.circleAverage_smul,
      smul_eq_mul]
    rfl
  have he : (fun z => f z * (-a * (Δ f) z)) = fun z => -a * (f z * (Δ f) z) := by
    funext z
    ring
  rw [curvatureTerm,ha,he,integral_const_mul,dirichlet]
  have h := disk_green hf hf
  rw [show (∫ z in D, f z * (Δ f) z) = 2 * π * boundaryMean F -
      (∫ z in D, fderiv ℝ f z 1 * fderiv ℝ f z 1 + fderiv ℝ f z I * fderiv ℝ f z I)
    from eq_sub_of_add_eq' h]
  field_simp [Real.pi_ne_zero]
  ring

end DiskDet.Sobolev.Spectral

