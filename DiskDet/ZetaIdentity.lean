import DiskDet.ZetaNumerator

/-! # Continuing the integrated real identity to the regular point -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


theorem analytic_real_ray {F G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F strip) (hg : AnalyticOnNhd ℂ G strip)
    (he : ∀ p : ℝ, 2 < p → F p = G p) : EqOn F G strip := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg strip_connected
    (show ((2 : ℝ) : ℂ) ∈ strip by norm_num [strip])
  have ht : Tendsto Complex.ofReal (𝓝[>] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (show 2 < x from hx).ne' (Complex.ofReal_injective h)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact he p hp

variable {f g : ℂ → ℝ} {hf : ContDiff ℝ ∞ f} {hg : ContDiff ℝ ∞ g}
  (N : (system hf).Numerator) (M : (system hg).Numerator)

theorem difference_derivative {J : ℂ → ℂ} (hj : AnalyticOnNhd ℂ J strip)
    (he : ∀ p : ℝ, 2 < p → zeta hf p - zeta hg p = 2*(p : ℂ)*(J p / poles p)) :
    deriv N.continuation 0 - deriv M.continuation 0 = 2*(J 0 / poles 0) := by
  have hi : AnalyticOnNhd ℂ (fun s => 2*s*J s) strip := by
    intro s hs
    exact (analyticAt_const.mul analyticAt_id).mul (hj s hs)
  have e : EqOn (fun s => N.fn s - M.fn s) (fun s => 2*s*J s) strip := by
    apply analytic_real_ray (fun s hs => (N.regular s hs).sub (M.regular s hs)) hi
    intro p hp
    have hs : 1 < (p:ℂ).re := by rw [Complex.ofReal_re]; linarith
    have h : poles p ≠ 0 := by
      apply mul_ne_zero
      · exact sub_ne_zero.mpr (by intro hh; rw [hh,Complex.one_re] at hs; linarith)
      · exact sub_ne_zero.mpr (by intro hh; rw [hh] at hs; norm_num at hs)
    change N.fn p - M.fn p = 2*(p:ℂ)*J p
    rw [N.agrees _ hs,M.agrees _ hs,← mul_sub,← show zeta hf p = (system hf).zeta p from rfl,
      ← show zeta hg p = (system hg).zeta p from rfl,he p hp]
    field_simp
  have hz : (N.continuation - M.continuation) =ᶠ[𝓝 0] fun s => 2*s*(J s / poles s) := by
    filter_upwards [strip_open.mem_nhds strip_zero] with s hs
    simp only [Pi.sub_apply,System.Numerator.continuation,← sub_div]
    rw [show N.fn s - M.fn s = 2*s*J s from e hs,mul_div_assoc]
  have hd := ((hj 0 strip_zero).div (poles_analytic 0) poles_zero).differentiableAt
  rw [← deriv_sub N.at_zero.differentiableAt M.at_zero.differentiableAt,hz.deriv_eq]
  have h := (((hasDerivAt_id' (0 : ℂ)).const_mul (2:ℂ)).mul hd.hasDerivAt).deriv
  simpa using h

end DiskDet.Sobolev.Spectral

