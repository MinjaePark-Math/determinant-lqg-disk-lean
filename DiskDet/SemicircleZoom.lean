import DiskDet.SemicircleFull
import DiskDet.ChartEnergy

/-! # Dirichlet variance is independent of the center and radius

Conjugate the affine upper half-plane similarity by the Cayley map. The
isometric chart action transports the original trace functional. -/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable (x : ℝ) {r : ℝ} (hr : 0 < r)

def apex (x r : ℝ) := (x:ℂ) + r * Complex.I

theorem apex_im (x r : ℝ) : (apex x r).im = r := by simp [apex]

def zoom (x : ℝ) {r : ℝ} (hr : 0 < r) : Chart where
  u := -conj (apex x r + Complex.I) / (apex x r + Complex.I)
  a := (apex x r - Complex.I) / conj (apex x r + Complex.I)
  hu := by
    rw [norm_div,norm_neg,Complex.norm_conj,div_self]
    exact norm_ne_zero_iff.mpr (den (by rw [apex_im]; exact hr.le))
  ha := by
    rw [norm_div,Complex.norm_conj,← norm_div]
    exact chart_lt (by rw [apex_im]; exact hr)

include hr

theorem zoom_action {z : ℂ} (hz : 0 < z.im) :
    (zoom x hr).act (chart z) = window x r z := by
  have hd := (zoom x hr).denom (chart_lt hz).le
  have he := den (z := apex x r) (by rw [apex_im]; exact hr.le)
  have hf : conj (apex x r + Complex.I) ≠ 0 := (map_ne_zero _).mpr he
  have hg := den hz.le
  have hh := den (z := loc x r z) (by rw [loc_im]; exact (mul_pos hr hz).le)
  change (zoom x hr).u * ((chart z - (zoom x hr).a) /
    (1 - conj (zoom x hr).a * chart z)) = _
  rw [← mul_div_assoc,div_eq_iff hd]
  simp only [zoom,window,chart,map_div₀,starRingEnd_self_apply]
  field_simp
  simp only [apex,loc,map_add,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem trace_zoom (f : Test) :
    traceValue x r f = traceValue 0 1 ((zoom x hr).pull f) := by
  rw [trace_local]
  unfold traceValue avg
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have ha := arch_pos 0 one_pos hθ
  rw [localTest,if_pos ha,Function.comp_apply,Chart.pull_eq _ _
    (mem_ball_zero_iff.mpr (chart_lt ha)),zoom_action x hr ha]

theorem traceMap_zoom (u : H0) :
    traceMap x hr u = traceMap 0 one_pos ((zoom x hr).unitary u) := by
  have h : (fun v => traceMap x hr v) =
      (fun v => traceMap 0 one_pos ((zoom x hr).unitary v)) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    simp only [Function.comp_apply,Chart.unitary_into,trace_apply,trace_zoom x hr]
  exact congrFun h u

theorem traceVector_zoom :
    (zoom x hr).unitary (traceVector x hr) = traceVector 0 one_pos := by
  apply ext_inner_right ℝ
  intro u
  obtain ⟨v,rfl⟩ := (zoom x hr).unitary.surjective u
  rw [LinearIsometryEquiv.inner_map_map,trace_inner,trace_inner,traceMap_zoom x hr]

theorem dirichlet_variance :
    ‖traceVector x hr‖^2 = ‖traceVector 0 one_pos‖^2 := by
  rw [← traceVector_zoom x hr,LinearIsometryEquiv.norm_map]

end DiskDet.Semicircle
end
