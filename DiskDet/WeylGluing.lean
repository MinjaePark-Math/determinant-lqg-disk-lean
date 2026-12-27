import DiskDet.WeylDivisor

/-! # Gluing analytic Weyl differences across their individual zeros -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

/-- Agreement at real arguments on an open ray determines the holomorphic
function throughout the half-plane of absolutely convergent series. -/
theorem half_plane_identity {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z | 1 < z.re}) (hG : AnalyticOnNhd ℂ G {z | 1 < z.re})
    (h : ∀ p : ℝ, 2 < p → F p = G p) : EqOn F G {z | 1 < z.re} := by
  have hc : Convex ℝ {z : ℂ | 1 < z.re} :=
    convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) _
  apply hF.eqOn_of_preconnected_of_frequently_eq hG hc.isPreconnected
    (show ((2 : ℝ) : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)
  have ht : Tendsto Complex.ofReal (𝓝[>] (2:ℝ)) (𝓝[≠] ((2:ℝ):ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => (show 2 < x from hx).ne' (Complex.ofReal_injective e)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact h p hp

theorem gluing_divisors (F : ℝ → ℂ → ℂ) (G : ℂ → ℂ)
    (hr : ∀ c, AnalyticOnNhd ℂ (F c) strip)
    (he : ∀ c : ℝ, ∀ p : ℝ, 2 < p → F c p = weylDivisor c p * G p) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H strip ∧ (∀ p : ℝ, 2 < p → H p = G p) ∧
      ∀ c : ℝ, ∀ s ∈ strip, F c s = weylDivisor c s * H s := by
  have hcross (c d : ℝ) : EqOn (fun s => F c s * weylDivisor d s)
      (fun s => F d s * weylDivisor c s) strip := by
    apply analytic_real_ray (fun s hs => (hr c s hs).mul (analytic_divisor d s))
      (fun s hs => (hr d s hs).mul (analytic_divisor c s))
    intro p hp
    rw [Pi.mul_apply,Pi.mul_apply,he c p hp,he d p hp]
    ring
  choose w hw using exists_divisor
  let H (s : ℂ) := F (w s) s / weylDivisor (w s) s
  have he' (c : ℝ) (s : ℂ) (hs : s ∈ strip) : F c s = weylDivisor c s * H s := by
    unfold H
    rw [← mul_div_assoc,eq_div_iff (hw s),mul_comm (weylDivisor c s)]
    exact hcross c (w s) hs
  refine ⟨H,?_,?_,he'⟩
  · intro s hs
    apply ((hr (w s) s hs).div (analytic_divisor (w s) s) (hw s)).congr
    filter_upwards [strip_open.mem_nhds hs,
      (analytic_divisor (w s) s).continuousAt.eventually_ne (hw s)] with z hz hn
    rw [Pi.div_apply,he' (w s) z hz,mul_div_cancel_left₀ _ hn]
  · intro p hp
    unfold H
    rw [he _ p hp,mul_div_cancel_left₀ _ (hw _)]

end DiskDet.Sobolev.Spectral

