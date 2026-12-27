import DiskDet.GeometricHeat

/-! # Integrating the area, arclength and curvature coefficients along the metric path -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real
open Metric

theorem path_exponential (b : ℝ) :
    (∫ a in Ioc (0:ℝ) 1, b * Real.exp (a*b)) = Real.exp b - 1 := by
  have hd (x : ℝ) : HasDerivAt (fun a : ℝ => Real.exp (a*b)) (b * Real.exp (x*b)) x := by
    simpa only [one_mul,mul_comm b] using ((hasDerivAt_id' x).mul_const b).exp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (fun a : ℝ => b * Real.exp (a*b)) by fun_prop).intervalIntegrable _ _),
    one_mul,zero_mul,Real.exp_zero]

def areaChange (f : ℂ → ℝ) := ∫ z in D, Real.exp (2*f z) - 1

def rimChange (f : ℂ → ℝ) := 2 * π * boundaryMean (fun z => Real.exp (f z) - 1)

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

include hf in
theorem integrated_area :
    (averageCoeff (geometricCoeff f)).area = areaChange f / (8*π) := by
  let F (a : ℝ) (z : ℂ) := f z * Real.exp (2*a*f z)
  have := hf.continuous
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hi : IntegrableOn (Function.uncurry F) (Ioc (0:ℝ) 1 ×ˢ D) :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  have e (z : ℂ) : (∫ a in Ioc (0:ℝ) 1, F a z) = (Real.exp (2*f z) - 1) / 2 := by
    rw [← path_exponential,← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a _
    dsimp only [F]
    rw [show 2*a*f z = a*(2*f z) by ring]
    ring
  change (∫ a in Ioc (0:ℝ) 1, (∫ z in D, F a z) / (4 * π)) = _
  rw [integral_div,integral_integral_swap hi]
  simp_rw [e]
  rw [integral_div,areaChange]
  ring

include hf in
theorem integrated_rim :
    (averageCoeff (geometricCoeff f)).rim = -(rimChange f) / (8*Real.sqrt π) := by
  let F (a θ : ℝ) := f (circleMap 0 1 θ) * Real.exp (a*f (circleMap 0 1 θ))
  have := hf.continuous
  have := continuous_circleMap 0 1
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hi : IntegrableOn (Function.uncurry F) (Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  have e (a : ℝ) : rimTerm f a = -(∫ θ in Ioo (-π) π, F a θ) / (8*Real.sqrt π) := by
    unfold rimTerm boundaryMean
    rw [← angular_integral]
  change (∫ a in Ioc (0:ℝ) 1, rimTerm f a) = _
  simp_rw [e]
  rw [integral_div,integral_neg,integral_integral_swap hi,rimChange,boundaryMean,← angular_integral]
  simp only [F,path_exponential]

include hf in
theorem integrated_constant :
    (averageCoeff (geometricCoeff f)).value =
      dirichlet f / 12 + boundaryMean f / 6 + fluxMean f / 4 := by
  change (∫ a in Ioc (0:ℝ) 1, curvatureTerm f a) = _
  simp_rw [curvature_formula hf]
  let g := fun a : ℝ => a * (dirichlet f / 6)
  have hg : IntervalIntegrable g volume 0 1 :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_add
    (hg.add intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_add hg intervalIntegrable_const]
  simp only [g,intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,
    smul_eq_mul]
  ring

end DiskDet.Sobolev.Spectral

