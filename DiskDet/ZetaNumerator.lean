import DiskDet.HeatRemainder
import Mathlib.Analysis.Meromorphic.Basic

/-! # A canonical regularization of the spectral zeta series -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


/-- The two possible poles associated with the area and the boundary. -/
def poles (s : ℂ) := (s - 1) * (s - 1/2)

theorem poles_analytic (s : ℂ) : AnalyticAt ℂ poles s :=
  (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)

theorem poles_zero : poles 0 ≠ 0 := by norm_num [poles]

theorem strip_zero : (0 : ℂ) ∈ strip := by norm_num [strip]

theorem strip_connected : IsPreconnected strip := by
  have hc : Convex ℝ strip := convex_halfSpace_gt (Complex.reCLM.toLinearMap.isLinear) _
  exact hc.isPreconnected

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

/-- An analytic numerator on a connected half-plane crossing zero, fixed
by the actual eigenvalue series. No value of the determinant is specified. -/
structure System.Numerator where
  fn : ℂ → ℂ
  regular : AnalyticOnNhd ℂ fn strip
  agrees : ∀ s : ℂ, 1 < s.re → fn s = poles s * S.zeta s

variable {S}
namespace System.Numerator

def continuation (N : S.Numerator) (s : ℂ) := N.fn s / poles s

theorem on_series (N : S.Numerator) {s : ℂ} (hs : 1 < s.re) :
    N.continuation s = S.zeta s := by
  have hp : poles s ≠ 0 := by
    apply mul_ne_zero
    · apply sub_ne_zero.mpr
      intro e
      rw [e,Complex.one_re] at hs
      exact lt_irrefl _ hs
    · apply sub_ne_zero.mpr
      intro e
      rw [e] at hs
      norm_num at hs
  rw [continuation,N.agrees _ hs,mul_div_cancel_left₀ _ hp]

theorem meromorphic (N : S.Numerator) : MeromorphicOn N.continuation strip :=
  fun z hz => (N.regular z hz).meromorphicAt.fun_div (poles_analytic z).meromorphicAt

theorem at_zero (N : S.Numerator) : AnalyticAt ℂ N.continuation 0 :=
  (N.regular 0 strip_zero).div (poles_analytic 0) poles_zero

theorem unique {T : System hσ} (N : S.Numerator) (M : T.Numerator) :
    EqOn N.continuation M.continuation strip := by
  have e : N.fn =ᶠ[𝓝 (2 : ℂ)] M.fn := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    rw [N.agrees z hz,M.agrees z hz,S.zeta_eq T hz]
  have h := N.regular.eqOn_of_preconnected_of_eventuallyEq M.regular strip_connected
    (show (2 : ℂ) ∈ strip by norm_num [strip]) e
  intro z hz
  exact congrArg (fun t => t / poles z) (h hz)

theorem deriv_unique {T : System hσ} (N : S.Numerator) (M : T.Numerator) :
    deriv N.continuation 0 = deriv M.continuation 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [strip_open.mem_nhds strip_zero] with z hz
  exact N.unique M hz

end System.Numerator

end DiskDet.Sobolev.Spectral

