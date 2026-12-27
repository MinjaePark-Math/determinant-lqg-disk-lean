import Mathlib.Analysis.Complex.RemovableSingularity
import DiskDet.SpectralAnomaly

/-! # Analytic divided differences for constant conformal shifts -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

/-- The factor (exp(2cs) − 1)/(2s), regularized at s = 0. -/
def weylDivisor (c : ℝ) (s : ℂ) : ℂ :=
  (c:ℂ) * dslope Complex.exp 0 (2*c*s)

theorem analytic_exp_slope (s : ℂ) : AnalyticAt ℂ (dslope Complex.exp 0) s := by
  have h : DifferentiableOn ℂ (dslope Complex.exp 0) univ :=
    (Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ) ∈ 𝓝 (0:ℂ))).mpr
      Complex.differentiable_exp.differentiableOn
  exact h.analyticOnNhd isOpen_univ s (mem_univ _)

theorem analytic_divisor (c : ℝ) (s : ℂ) : AnalyticAt ℂ (weylDivisor c) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => 2*c*z) s := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul ((analytic_exp_slope _).comp h)

theorem divisor_identity (c : ℝ) (s : ℂ) :
    2*s * weylDivisor c s = Complex.exp (2*c*s) - 1 := by
  unfold weylDivisor
  rw [show 2*s * ((c:ℂ) * dslope Complex.exp 0 (2*c*s)) =
    2*c*s * dslope Complex.exp 0 (2*c*s) by ring]
  by_cases hz : 2*(c:ℂ)*s = 0
  · simp [hz]
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,Complex.exp_zero,
    mul_div_cancel₀ _ hz]

theorem divisor_zero (c : ℝ) : weylDivisor c 0 = c := by
  simp [weylDivisor,dslope_same,Complex.deriv_exp]

/-- The divided differences have no common zero, including at the origin. -/
theorem exists_divisor (s : ℂ) : ∃ c : ℝ, weylDivisor c s ≠ 0 := by
  have h : ContinuousAt (fun c : ℝ => 2*(c:ℂ)*s) 0 := by fun_prop
  have hc := (analytic_exp_slope _).continuousAt.comp h
  obtain ⟨c,hc',he⟩ := (hc.eventually_ne (y := 0)
    (by simp [dslope_same,Complex.deriv_exp])).exists_gt
  exact ⟨c,mul_ne_zero (Complex.ofReal_ne_zero.mpr hc'.ne') he⟩

end DiskDet.Sobolev.Spectral

