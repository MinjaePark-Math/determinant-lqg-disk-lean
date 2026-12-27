import DiskDet.InsertedContinuation
import DiskDet.ZetaIdentity
import DiskDet.DeterminantScale
import DiskDet.SpectralAnalytic

/-! # Transporting the flat zeta continuation along a nonconstant conformal path -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


def flat : ContDiff ℝ ∞ (fun _ : ℂ => (0:ℝ)) := contDiff_const

variable {f : ℂ → ℝ} {hf : ContDiff ℝ ∞ f} {P : Coeff}
  (M : (system flat).Numerator)

theorem on_half_plane (h : WeightedExpansion hf P) :
    ∀ s : ℂ, 1 < s.re → M.fn s + 2*s*insertNumerator hf P s = poles s * zeta hf s := by
  let U : Set ℂ := {z | 1 < z.re}
  have hc : Convex ℝ U := convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) _
  have hu : U ⊆ strip := by
    intro z hz
    change 1 < z.re at hz
    change -(1/2) < z.re
    linarith
  have h₁ : AnalyticOnNhd ℂ (fun s => M.fn s + 2*s*insertNumerator hf P s) U :=
    fun s hs => (M.regular s (hu hs)).add
      ((analyticAt_const.mul analyticAt_id).mul (insert_regular h s (hu hs)))
  have h₂ : AnalyticOnNhd ℂ (fun s => poles s * zeta hf s) U :=
    fun s hs => (poles_analytic s).mul ((system hf).analytic s hs)
  suffices e : EqOn (fun s => M.fn s + 2*s*insertNumerator hf P s)
      (fun s => poles s * zeta hf s) U from fun s hs => e (show s ∈ U from hs)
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
  have hp' : 2 < p := hp
  have hs : 1 < (p:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have he : zeta hf p - zeta flat p = 2*(p:ℂ)*J hf p := by
    rw [J]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      zeta_variation hf (show 1 < p by linarith)
  change M.fn p + 2*(p:ℂ)*insertNumerator hf P p = poles p * zeta hf p
  rw [M.agrees _ hs,← show zeta flat p = (system flat).zeta p from rfl,
    insert_agrees h hp',(sub_eq_iff_eq_add.mp he)]
  ring

def transport (h : WeightedExpansion hf P) : (system hf).Numerator where
  fn s := M.fn s + 2*s*insertNumerator hf P s
  regular s hs := (M.regular s hs).add
    ((analyticAt_const.mul analyticAt_id).mul (insert_regular h s hs))
  agrees := on_half_plane M h

theorem conformal_derivative (N : (system hf).Numerator) (h : WeightedExpansion hf P) :
    deriv N.continuation 0 - deriv M.continuation 0 = 2*(P.value:ℂ) := by
  rw [difference_derivative N M (insert_regular h) (fun _ hp => variation_on_ray h hp),
    insert_at_zero]

theorem conformal_ratio (N : (system hf).Numerator) (h : WeightedExpansion hf P) :
    N.determinant / M.determinant = (Real.exp (-(2*P.value)) : ℂ) := by
  rw [System.Numerator.determinant,System.Numerator.determinant,
    ← Complex.exp_sub,show -deriv N.continuation 0 - -deriv M.continuation 0 =
      -(deriv N.continuation 0 - deriv M.continuation 0) by ring,conformal_derivative M N h,Complex.ofReal_exp]
  push_cast
  rfl

end DiskDet.Sobolev.Spectral

