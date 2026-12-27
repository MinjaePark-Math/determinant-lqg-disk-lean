import DiskDet.SemicircleFunctional
import DiskDet.SemicircleEnergy

/-! # Averaging localized trace energies over centers

Every image half-disk lies in a strip of width 2r in Cayley coordinates.
After exchanging the center and area integrals each point is counted
over at most this length, independently of the compact test.
-/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 100000

def lineCoord (z : ℂ) := (CayleyKernel.f z).re

theorem line_meas : Measurable lineCoord := by
  unfold lineCoord CayleyKernel.f MobiusChart.cayley
  exact Complex.continuous_re.measurable.comp (measurable_const.mul
    ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))

def strip (r : ℝ) := {p : ℝ × ℂ | p.1 ∈ Ioc (lineCoord p.2-r) (lineCoord p.2+r)}
def windowCost (r : ℝ) (f : Test) :=
  (strip r).indicator (fun p => gradSize f.val p.2 ^ 2)

variable (R : ℝ) {r : ℝ} (hr : 0 < r) (f : Test)

theorem strip_meas (r : ℝ) : MeasurableSet (strip r) :=
  (measurableSet_lt ((line_meas.comp measurable_snd).sub measurable_const) measurable_fst).inter
    (measurableSet_le measurable_fst ((line_meas.comp measurable_snd).add measurable_const))

theorem windowCost_meas (r : ℝ) : Measurable (windowCost r f) :=
  (((gradSize_cont (smooth f)).measurable.comp measurable_snd).pow_const 2).indicator (strip_meas r)

theorem windowCost_int (r : ℝ) :
    Integrable (windowCost r f) ((segment R).prod (volume.restrict D)) := by
  exact ((Spectral.disk_int ((gradSize_cont (smooth f)).pow 2)).integrable.comp_snd
    (μ := segment R)).indicator (strip_meas r)

include hr

theorem windowCost_fiber (z : ℂ) :
    (∫ x, windowCost r f (x,z) ∂segment R) ≤ (2*r) * gradSize f.val z ^ 2 := by
  let S := Ioc (lineCoord z-r) (lineCoord z+r)
  have he : (fun x => windowCost r f (x,z)) = S.indicator (fun _ => gradSize f.val z ^ 2) := by
    funext x
    by_cases h : x ∈ S
    · rw [windowCost,indicator_of_mem (show (x,z) ∈ strip r from h),indicator_of_mem h]
    rw [windowCost,indicator_of_notMem (show (x,z) ∉ strip r from h),indicator_of_notMem h]
  rw [he,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hl : (segment R) S ≤ volume S := Measure.restrict_le_self _
  unfold Measure.real
  apply (ENNReal.toReal_mono (measure_Ioc_lt_top.ne) hl).trans
  rw [Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
  linarith

theorem windowCost_total :
    (∫ p, windowCost r f p ∂((segment R).prod (volume.restrict D))) ≤
      2*r * (2*π*‖into f‖^2) := by
  rw [integral_prod_symm _ (windowCost_int R f r),← energy_into f,← integral_const_mul]
  exact integral_mono (windowCost_int R f r).integral_prod_right
    ((Spectral.disk_int ((gradSize_cont (smooth f)).pow 2)).const_mul _)
    (windowCost_fiber R hr f)

theorem windowCost_point (x : ℝ) :
    π * traceValue x r f ^ 2 ≤ (2 * π + 1)^2 * ∫ w in D, windowCost r f (x,w) := by
  rw [trace_local f x (r := r)]
  refine (trace_energy (local_smooth f x hr) (fun z hz => local_zero f x r hz)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (cap_energy f x hr).trans
  let S := {z | (x,z) ∈ strip r}
  have hm : MeasurableSet S := (measurable_const.prodMk measurable_id) (strip_meas r)
  have he : (fun w => windowCost r f (x,w)) = S.indicator (fun w => gradSize f.val w ^ 2) := by
    funext w
    by_cases h : w ∈ S
    · rw [windowCost,indicator_of_mem (show (x,w) ∈ strip r from h),indicator_of_mem h]
    rw [windowCost,indicator_of_notMem (show (x,w) ∉ strip r from h),indicator_of_notMem h]
  rw [he,setIntegral_indicator hm]
  refine setIntegral_mono_set ((Spectral.disk_int ((gradSize_cont (smooth f)).pow 2)).mono_set
    inter_subset_left) (ae_of_all _ fun z => sq_nonneg _) ?_
  apply ae_of_all
  intro w hw
  refine ⟨window_in x hr hw,?_⟩
  obtain ⟨z,hz,rfl⟩ := hw
  have hh : lineCoord (window x r z) = x + r * z.re := by
    unfold lineCoord window
    rw [inverse_chart (by rw [loc_im];exact mul_nonneg hr.le hz.2.le)]
    simp [loc]
  change x ∈ Ioc (lineCoord _ - r) (lineCoord _ + r)
  rw [hh]
  have h := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz.1))
  constructor <;> nlinarith [h.1,h.2]

omit hr in
theorem trace_meas : Measurable (fun x => traceValue x r f) := by
  have hc : Measurable (fun p : ℝ × ℝ => circleMap p.1 r p.2) :=
    (show Continuous (fun p : ℝ × ℝ => circleMap p.1 r p.2) by unfold circleMap;fun_prop).measurable
  have hm : Measurable chart :=
    (measurable_id.sub measurable_const).div (measurable_id.add measurable_const)
  have hh := (smooth f).continuous.measurable.comp (hm.comp hc)
  simp only [traceValue,avg,intervalIntegral.integral_of_le pi_pos.le]
  exact measurable_const.mul (hh.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 π))).measurable

theorem trace_integral_bound :
    (∫ x, traceValue x r f ^ 2 ∂segment R) ≤ 2*r * traceConst^2 * ‖into f‖^2 := by
  have hi : Integrable (fun x => traceValue x r f ^ 2) (segment R) := by
    refine (integrable_const (2 * (2 * π + 1)^2 * ‖into f‖ ^ 2)).mono' ((trace_meas (r := r) f).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact trace_bound_sq f x hr
  have h := integral_mono (hi.const_mul π)
    ((windowCost_int R f r).integral_prod_left.const_mul ((2*π+1)^2)) (windowCost_point hr f)
  rw [integral_const_mul,integral_const_mul,← integral_prod _ (windowCost_int R f r)] at h
  apply le_of_mul_le_mul_left _ pi_pos
  refine h.trans ((mul_le_mul_of_nonneg_left (windowCost_total R hr f) (sq_nonneg _)).trans ?_)
  unfold traceConst
  rw [mul_pow (√2),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by ring)

omit hr in
theorem approx_tests (u : H0) : ∃ f : ℕ → Test, Tendsto (fun n => into (f n)) atTop (𝓝 u) := by
  obtain ⟨f,hf,hl⟩ := mem_closure_iff_seq_limit.mp (dense_into u)
  choose v hv using hf
  exact ⟨v,by simpa only [hv] using hl⟩

theorem traceMap_meas (u : H0) : Measurable (fun x => traceMap x hr u) := by
  obtain ⟨v,hv⟩ := approx_tests u
  apply measurable_of_tendsto_metrizable' atTop (fun n => trace_meas (r := r) (v n))
  apply tendsto_pi_nhds.mpr
  intro x
  simp_rw [← trace_apply x hr]
  exact (traceMap x hr).continuous.continuousAt.tendsto.comp hv

theorem traceMap_integral_bound (u : H0) :
    (∫ x, (traceMap x hr u)^2 ∂segment R) ≤ 2*r * traceConst^2 * ‖u‖^2 := by
  obtain ⟨v,hv⟩ := approx_tests u
  have ht : Tendsto (fun n => ∫ x, (traceMap x hr (into (v n)))^2 ∂segment R) atTop
      (𝓝 (∫ x, (traceMap x hr u)^2 ∂segment R)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (traceConst * (‖u‖+1))^2)
      (Eventually.of_forall fun n => ((traceMap_meas hr _).pow_const 2).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one ‖u‖))] with n hn
      filter_upwards with x
      rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,← norm_eq_abs,trace_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) ((trace_bound x hr _).trans
        (mul_le_mul_of_nonneg_left hn.le (by unfold traceConst; positivity))) _
    · filter_upwards with x
      exact ((traceMap x hr).continuous.continuousAt.tendsto.comp hv).pow 2
  apply le_of_tendsto_of_tendsto' ht ((hv.norm.pow 2).const_mul (2*r*traceConst^2))
  intro n
  simp_rw [trace_apply]
  exact trace_integral_bound R hr (v n)

end DiskDet.Semicircle
end
