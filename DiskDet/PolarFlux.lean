import DiskDet.DiskFlux

/-! # Polar derivatives for the disk integration by parts formula -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Complex
open scoped Real

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (L : ℂ →L[ℝ] ℝ)

def angularPart (g : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ) (r θ : ℝ) : ℝ :=
  let u := circleMap 0 1 θ
  fderiv ℝ g (r • u) (r • (u*I)) * L (u*I) - g (r • u) * L u

include hg in
theorem angular_deriv (r θ : ℝ) :
    HasDerivAt (fun s => g (r • circleMap 0 1 s) * L (circleMap 0 1 s * I))
      (angularPart g L r θ) θ := by
  let u := circleMap 0 1 θ
  have hc := hasDerivAt_circleMap 0 1 θ
  have hr : HasDerivAt (fun s => r • circleMap 0 1 s) (r • (u*I)) θ := hc.const_smul r
  have hf := ((hg.differentiable (by simp) (r • u)).hasFDerivAt).comp_hasDerivAt θ hr
  have hd := L.hasFDerivAt.comp_hasDerivAt θ (hc.mul_const I)
  convert hf.fun_mul hd using 1
  simp [angularPart,u,mul_assoc,sub_eq_add_neg]

include hg in
theorem angular_cont : Continuous (Function.uncurry (angularPart g L)) := by
  have hc := hg.continuous
  have hd := hg.continuous_fderiv (by simp)
  have hu := continuous_circleMap 0 1
  change Continuous (fun p : ℝ × ℝ => angularPart g L p.1 p.2)
  unfold angularPart
  fun_prop

include hg in
theorem angular_zero (r : ℝ) : ∫ θ in Ioo (-π) π, angularPart g L r θ = 0 := by
  have hp : circleMap 0 1 (-π) = circleMap 0 1 π := by
    simpa only [show -π+2*π = π by ring] using (periodic_circleMap 0 1 (-π)).symm
  have hc : Continuous (angularPart g L r) :=
    (angular_cont hg L).comp (continuous_const.prodMk continuous_id)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => angular_deriv hg L r x)
      (hc.intervalIntegrable _ _),hp,sub_self]

include hg in
theorem radial_integral (u : ℂ) :
    (∫ r in Ioo (0:ℝ) 1, (g (r • u) + r * fderiv ℝ g (r • u) u) * L u) = g u * L u := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => (s * g (s • u)) * L u)
      ((g (r • u) + r * fderiv ℝ g (r • u) u) * L u) r := by
    have hru : HasDerivAt (fun s : ℝ => s • u) u r := by
      simpa using (hasDerivAt_id' r).smul_const u
    have hfr := ((hg.differentiable (by simp) (r • u)).hasFDerivAt).comp_hasDerivAt r hru
    simpa only [one_mul,Function.comp_def] using ((hasDerivAt_id' r).fun_mul hfr).mul_const (L u)
  have hc : Continuous (fun r : ℝ => (g (r • u) + r * fderiv ℝ g (r • u) u) * L u) := by
    have := hg.continuous
    have hd' := hg.continuous_fderiv (by simp)
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp

end DiskDet.Sobolev.Spectral

