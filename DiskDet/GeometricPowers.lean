import DiskDet.DiskPolarIntegral
import DiskDet.DiskAnomaly

/-! # Integrability in the conformal parameter of the two leading heat coefficients -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped Real
open Metric

def areaTerm (f : ℂ → ℝ) (a : ℝ) :=
  (∫ z in D, f z * Real.exp (2*a*f z)) / (4 * π)

def rimTerm (f : ℂ → ℝ) (a : ℝ) :=
  -(2 * π * boundaryMean (fun z => f z * Real.exp (a*f z))) / (8 * Real.sqrt π)

theorem area_int {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (areaTerm f) (Ioc 0 1) := by
  let F (p : ℝ × ℂ) := f p.2 * Real.exp (2*p.1*f p.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hi : IntegrableOn F (Ioc (0:ℝ) 1 ×ˢ D) :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left.div_const (4*π)

theorem rim_int {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (rimTerm f) (Ioc 0 1) := by
  let F (p : ℝ × ℝ) := f (circleMap 0 1 p.2) * Real.exp (p.1 * f (circleMap 0 1 p.2))
  have hc : Continuous F := by
    have := continuous_circleMap 0 1
    unfold F
    fun_prop
  have hi : IntegrableOn F (Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  have e : rimTerm f = fun a => -(∫ θ in Ioo (-π) π, F (a,θ)) / (8*Real.sqrt π) := by
    funext a
    unfold rimTerm boundaryMean
    rw [← angular_integral]
  rw [e]
  exact hi.integral_prod_left.neg.div_const _

end DiskDet.Sobolev.Spectral

