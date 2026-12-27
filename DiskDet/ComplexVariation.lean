import DiskDet.FullMellin
import DiskDet.TransportZeta

/-! # Complex conformal variation throughout the half-plane of absolute convergence -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

/-- No asymptotic expansion or continuation is required for this identity. -/
theorem complex_variation {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma s * (zeta hf s - zeta flat s) = 2*s*mellin (averagedHeat hf) s := by
  let U : Set ℂ := {z | 1 < z.re}
  have hc : Convex ℝ U := convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) _
  have hg : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    change 1 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n e
    rw [e,Complex.neg_re,Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : AnalyticOnNhd ℂ (fun s => Complex.Gamma s * (zeta hf s - zeta flat s)) U :=
    fun z hz => (hg z hz).mul (((system hf).analytic z hz).sub ((system flat).analytic z hz))
  have h₂ : AnalyticOnNhd ℂ (fun s => 2*s*mellin (averagedHeat hf) s) U :=
    fun z hz => (analyticAt_const.mul analyticAt_id).mul (averaged_holomorphic hf z hz)
  suffices e : EqOn (fun s => Complex.Gamma s * (zeta hf s - zeta flat s))
      (fun s => 2*s*mellin (averagedHeat hf) s) U from e (show s ∈ U from hs)
  apply h₁.eqOn_of_preconnected_of_frequently_eq h₂ hc.isPreconnected
    (show ((2 : ℝ) : ℂ) ∈ U by norm_num [U])
  have ht : Tendsto Complex.ofReal (𝓝[>] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => (show 2 < x from hx).ne' (Complex.ofReal_injective e)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 1 < p := lt_trans one_lt_two (show 2 < p from hp)
  change Complex.Gamma p * (zeta hf p - zeta flat p) = 2*(p:ℂ)*mellin (averagedHeat hf) p
  rw [full_averaged_mellin hp',zeta_variation hf hp']
  push_cast
  ring

theorem heat_mellin_variation {s : ℂ} (hs : 1 < s.re) :
    mellin (system hf).heatC s - mellin (system flat).heatC s =
      2*s*mellin (averagedHeat hf) s := by
  rw [System.mellin_heat _ hs,System.mellin_heat _ hs,← mul_sub]
  exact complex_variation hf hs

end DiskDet.Sobolev.Spectral

