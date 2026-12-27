import DiskDet.SemicircleChart

/-! # Mixed logarithmic kernel and semicircle average -/
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle
open HarmonicKernel
set_option maxHeartbeats 500000

variable {r s t x y : ℝ} {z w : ℂ}

def cross (z : ℂ) (y t : ℝ) := K (chart z) (t * chart y)
def mixed (x s y t : ℝ) := avg x s fun z => cross z y t
def traceK (x y : ℝ) := K (chart x) (chart y)

theorem trace_formula (hne : x ≠ y) :
    traceK x y = -2 * log |x-y| + correction x + correction y := by
  have h := chart_harmonic (z := x) (by simp) y (by exact_mod_cast hne)
  rwa [norm_sub_rev, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h

theorem cross_one (z : ℂ) (y : ℝ) : cross z y 1 = K (chart z) (chart y) := by
  simp [cross]

theorem radial_norm (y : ℝ) (ht : 0 ≤ t) : ‖(t:ℂ) * chart y‖ = t := by
  rw [norm_mul,chart_real,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

theorem radial_pair (x r y t : ℝ) :
    K (r * chart x) (t * chart y) = cross x y (r*t) := by
  unfold cross K
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  congr 3
  ring

theorem cross_ne (hz : 0 ≤ z.im) (y : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    1 - chart z * conj ((t:ℂ)*chart y) ≠ 0 := by
  have hl : ‖chart z * conj ((t:ℂ)*chart y)‖ < 1 := by
    rw [norm_mul,Complex.norm_conj,radial_norm y ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left ht (chart_le hz)) ht'
  exact sub_ne_zero.mpr fun he => by rw [← he,norm_one] at hl; exact lt_irrefl _ hl

theorem cross_cont (y : ℝ) (hz : 0 ≤ z.im)
    (hn : 1 - chart z * conj ((t:ℂ)*chart y) ≠ 0) :
    ContinuousAt (fun p : ℂ × ℝ => cross p.1 y p.2) (z,t) := by
  unfold cross K
  refine continuousAt_const.mul (ContinuousAt.log (ContinuousAt.norm ?_) (norm_ne_zero_iff.mpr hn))
  have hc : ContinuousAt (fun p : ℂ × ℝ => chart p.1) (z,t) :=
    (chart_cont hz).comp (f := fun p : ℂ × ℝ => p.1) (x := (z,t)) continuousAt_fst
  have hg : ContinuousAt (fun p : ℂ × ℝ => conj ((p.2:ℂ)*chart y)) (z,t) := by fun_prop
  exact continuousAt_const.sub (hc.mul hg)

theorem cross_cont_one (hne : x ≠ y) :
    ContinuousAt (fun p : ℂ × ℝ => cross p.1 y p.2) ((x:ℂ),1) := by
  apply cross_cont _ (by simp)
  simp only [Complex.ofReal_one,one_mul]
  intro he
  have he' := congrArg (fun u => u * chart y) (sub_eq_zero.mp he)
  have hyy : conj (chart y) * chart y = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,chart_real];norm_num
  simp only [one_mul,mul_assoc,hyy,mul_one] at he'
  have hh := congrArg CayleyKernel.f he'
  rw [inverse_chart (by simp),inverse_chart (by simp)] at hh
  exact hne (Complex.ofReal_injective hh.symm)

theorem good_cross (x y : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) :
    Good x s (fun z => cross z y t) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le pi_pos.le]
  intro θ hθ
  have hi := arch_im x hs hθ
  have hc : ContinuousAt (fun a => (circleMap x s a, t)) θ :=
    (continuous_circleMap (x:ℂ) s).continuousAt.prodMk_nhds continuousAt_const
  exact ((cross_cont y hi (cross_ne hi y ht ht')).comp
    (f := fun a => (circleMap x s a,t)) hc).continuousWithinAt

theorem chord_control (hu : ‖z‖ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖1-z‖ ≤ 2 * ‖1 - (t:ℂ)*z‖ := by
  have hn : ‖(t:ℂ)*z‖ ≤ t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hu
  have hd := norm_sub_norm_le (1:ℂ) ((t:ℂ)*z)
  rw [norm_one] at hd
  have he := dist_triangle (1:ℂ) ((t:ℂ)*z) z
  simp only [dist_eq_norm] at he
  have hb : ‖(t:ℂ)*z-z‖ ≤ 1-t := by
    rw [← sub_one_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht'),neg_sub]
    exact mul_le_of_le_one_right (by linarith) hu
  linarith

theorem cross_upper (hz : 0 ≤ z.im) (y : ℝ) (hn : z ≠ (y:ℂ))
    (ht : 0 ≤ t) (ht' : t < 1) :
    cross z y t ≤ -2 * log ‖(y:ℂ)-z‖ + correction z + correction y + 2*log 2 := by
  rw [← chart_harmonic hz y hn]
  have he : 0 < ‖1 - chart z * conj (chart y)‖ := by
    have hzy : chart z ≠ chart y := by
      intro h
      apply hn
      rw [← inverse_chart hz,h,inverse_chart (by simp)]
    have hyy : chart y * conj (chart y) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chart_real];norm_num
    rw [show 1 - chart z * conj (chart y) = (chart y - chart z) * conj (chart y)
      by rw [sub_mul,hyy],norm_mul,Complex.norm_conj,chart_real,mul_one]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hzy.symm)
  have hb : ‖1 - chart z * conj (chart y)‖ ≤ 2 * ‖1 - chart z * conj ((t:ℂ)*chart y)‖ := by
    rw [map_mul,Complex.conj_ofReal,mul_left_comm (chart z) (t:ℂ)]
    apply chord_control _ ht ht'.le
    rw [norm_mul,Complex.norm_conj,chart_real,mul_one]
    exact chart_le hz
  have h := log_le_log he hb
  rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr (cross_ne hz y ht ht'))] at h
  unfold cross K
  linarith only [h]

theorem arch_pos (x : ℝ) (hs : 0 < s) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 < (circleMap x s θ).im := by
  simp only [circleMap,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  exact mul_pos hs (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

theorem avg_compare {f g : ℂ → ℝ} (hf : Good x s f) (hg : Good x s g)
    (h : ∀ θ ∈ Ioo (0:ℝ) π, f (circleMap x s θ) ≤ g (circleMap x s θ)) :
    avg x s f ≤ avg x s g := by
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
  apply integral_mono_ae hf.1 hg.1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact (ae_restrict_mem measurableSet_Ioo).mono h

theorem mixed_upper (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) (hne : x ≠ y) :
    mixed x s y t ≤ traceK x y + 2*s + 2*log 2 := by
  have hg : Good x s (fun w => log ‖(y:ℂ)-w‖) := by
    simp_rw [norm_sub_rev (y:ℂ)]
    exact half_good (circleIntegrable_log_norm_sub_const _)
  have hf := (hg.mul (-2)).add (good_cont correction_cont x s)
  have h := avg_compare (good_cross x y hs ht ht')
    (hf.add (good_const x s (correction y + 2*log 2))) (by
      intro θ hθ
      have hi := arch_pos x hs hθ
      have hn : circleMap x s θ ≠ (y:ℂ) := by
        intro he
        rw [he,Complex.ofReal_im] at hi
        exact lt_irrefl _ hi
      rw [← add_assoc]
      exact cross_upper hi.le y hn ht ht')
  rw [avg_add hf (good_const _ _ _),avg_add (hg.mul (-2)) (good_cont correction_cont x s),
    avg_const,avg_mul, real_log_avg x y hs] at h
  have hl := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne)) (le_max_right s |x-y|)
  rw [mixed, trace_formula hne]
  linarith only [h,hl,le_of_abs_le (correction_error x hs)]

theorem mixed_limit {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hv : Tendsto v atTop (𝓝[<] 1)) (hne : x ≠ y) :
    Tendsto (fun n => mixed x (u n) y (v n)) atTop (𝓝 (traceK x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendsto_nhdsWithin_iff.mp hv).1
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (cross_cont_one hne) (ε/2) (by positivity)
  filter_upwards [hu.eventually self_mem_nhdsWithin, hv.eventually self_mem_nhdsWithin,
    ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (tendsto_nhdsWithin_iff.mp hu).1.eventually (gt_mem_nhds hδ),
    (Metric.tendsto_nhds.mp ht δ hδ)] with n hn hn' hp hs ht'
  have hi := good_cross x y (show 0 < u n from hn) hp.le hn'
  have he (θ : ℝ) : |cross (circleMap x (u n) θ) y (v n) - traceK x y| ≤ ε/2 := by
    have hb : dist (circleMap x (u n) θ,v n) ((x:ℂ), (1:ℝ)) < δ := by
      rw [Prod.dist_eq,dist_eq_norm,radius x θ hn,max_lt_iff]
      exact ⟨hs,ht'⟩
    have h := hd hb
    simp only [Real.dist_eq,cross_one] at h
    exact h.le
  have hl := avg_mono (good_const x (u n) (traceK x y - ε/2)) hi
    (fun θ _ => by linarith only [(abs_le.mp (he θ)).1])
  have hr := avg_mono hi (good_const x (u n) (traceK x y + ε/2))
    (fun θ _ => by linarith only [(abs_le.mp (he θ)).2])
  rw [avg_const] at hl hr
  rw [Real.dist_eq,abs_lt,mixed]
  constructor <;> linarith

theorem cross_limit {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) (hne : x ≠ y) :
    Tendsto (fun n => cross x y (v n)) atTop (𝓝 (traceK x y)) := by
  have he : Tendsto (fun n => ((x:ℂ),v n)) atTop (𝓝 ((x:ℂ),(1:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds hv
  simpa only [Function.comp_def,cross_one,traceK] using (cross_cont_one hne).tendsto.comp he

theorem paired_limit {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hv : Tendsto v atTop (𝓝[>] 0)) (hne : x ≠ y) :
    Tendsto (fun n => paired correction x (u n) y (v n)) atTop (𝓝 (traceK x y)) := by
  have ht : Tendsto (fun i => u i + v i) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp hu).1.add (tendsto_nhdsWithin_iff.mp hv).1
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h2 : Tendsto (fun i => 2 * (u i + v i)) atTop (𝓝 0) := by simpa using ht.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ h2
  filter_upwards [hu.eventually self_mem_nhdsWithin, hv.eventually self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne)))] with i hi hj hl
  rw [Real.dist_eq,paired_exact correction_cont hi hj (le_of_lt hl),trace_formula hne,abs_le]
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp (correction_error x hi)
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp (correction_error y hj)
  constructor <;> linarith

end DiskDet.Semicircle
end
