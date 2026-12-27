import DiskDet.CayleyKernel

/-! # Semicircle averages of the half-plane Neumann kernel

For the regularization in Appendix A, compute the actual angular integrals of
the direct and reflected logarithms, including coincident and intersecting
semicircles. These are deterministic covariance calculations. Coupling the
corresponding GFF averages to the radial field is a separate step. -/

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle
set_option maxHeartbeats 280000

def avg (x r : ℝ) (f : ℂ → ℝ) : ℝ :=
  π⁻¹ * ∫ t in (0:ℝ)..π, f (circleMap x r t)

def Good (x r : ℝ) (f : ℂ → ℝ) :=
  IntervalIntegrable (fun t => f (circleMap x r t)) volume 0 π

variable {x y r s : ℝ} {f g : ℂ → ℝ}

theorem good_const (x r c : ℝ) : Good x r (fun _ => c) := intervalIntegrable_const

theorem Good.add (hf : Good x r f) (hg : Good x r g) :
    Good x r (fun z => f z + g z) := IntervalIntegrable.add hf hg

theorem Good.mul (hf : Good x r f) (c : ℝ) : Good x r (fun z => c * f z) :=
  IntervalIntegrable.const_mul hf c

theorem avg_add (hf : Good x r f) (hg : Good x r g) :
    avg x r (fun z => f z + g z) = avg x r f + avg x r g := by
  rw [avg,intervalIntegral.integral_add hf hg,mul_add]; rfl

theorem avg_mul (x r c : ℝ) (f : ℂ → ℝ) :
    avg x r (fun z => c * f z) = c * avg x r f := by
  rw [avg,avg,intervalIntegral.integral_const_mul]; ring

@[simp] theorem avg_const (x r c : ℝ) : avg x r (fun _ => c) = c := by
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ pi_pos.ne']

theorem avg_mono (hf : Good x r f) (hg : Good x r g)
    (h : ∀ t ∈ Set.Icc (0:ℝ) π, f (circleMap x r t) ≤ g (circleMap x r t)) :
    avg x r f ≤ avg x r g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on pi_pos.le hf hg h) (by positivity)

theorem radius (x t : ℝ) (hr : 0 < r) : ‖circleMap x r t - x‖ = r := by
  simp [circleMap_sub_center, abs_of_pos hr]

theorem reflected (x r t : ℝ) : conj (circleMap x r t) = circleMap x r (2*π-t) := by
  rw [sub_eq_neg_add, periodic_circleMap]
  simp [circleMap, ← Complex.exp_conj]

theorem half_good (hf : CircleIntegrable f x r) : Good x r f := by
  apply IntervalIntegrable.mono_set hf
  rw [Set.uIcc_of_le pi_pos.le, Set.uIcc_of_le two_pi_pos.le]
  exact Set.Icc_subset_Icc le_rfl (by linarith [pi_pos])

theorem reflect_good (hf : CircleIntegrable f x r) :
    Good x r (fun w => f (conj w)) := by
  have h := (IntervalIntegrable.comp_sub_left hf (2*π)).symm
  rw [sub_self,sub_zero] at h
  exact half_good (f := fun w => f (conj w)) (by
    unfold CircleIntegrable
    simp_rw [reflected]
    exact h)

theorem reflection (hf : CircleIntegrable f x r) :
    avg x r (fun w => f w + f (conj w)) = 2 * circleAverage f x r := by
  have h : IntervalIntegrable (fun t => f (circleMap x r t)) volume π (2*π) := by
    apply IntervalIntegrable.mono_set hf
    rw [Set.uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π), Set.uIcc_of_le two_pi_pos.le]
    exact Set.Icc_subset_Icc pi_pos.le le_rfl
  rw [avg,intervalIntegral.integral_add (half_good hf) (reflect_good hf)]
  simp only [reflected]
  rw [intervalIntegral.integral_comp_sub_left (fun t => f (circleMap x r t)),
    sub_zero,show 2*π-π=π by ring,intervalIntegral.integral_add_adjacent_intervals (half_good hf) h]
  unfold circleAverage
  rw [smul_eq_mul]
  field_simp

theorem log_avg (hr : 0 < r) (c z : ℂ) :
    circleAverage (fun w => log ‖w-z‖) c r = log (max r ‖c-z‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  rcases le_total ‖c-z‖ r with h|h
  · rw [max_eq_left h, (posLog_eq_zero_iff _).mpr,add_zero]
    rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact h
  · rw [max_eq_right h,posLog_eq_log,log_mul (by positivity) (hr.trans_le h).ne',log_inv]
    · ring
    · rw [abs_of_nonneg (by positivity),le_inv_mul_iff₀ hr,mul_one]
      exact h

def singular (z w : ℂ) := -(log ‖w-z‖ + log ‖conj w-z‖)

theorem good_singular (x r : ℝ) (z : ℂ) : Good x r (singular z) := by
  have h : CircleIntegrable (fun w => log ‖w-z‖) x r := circleIntegrable_log_norm_sub_const _
  simpa only [singular,neg_one_mul] using ((half_good h).add (reflect_good h)).mul (-1)

theorem singular_avg (x : ℝ) (hr : 0 < r) (z : ℂ) :
    avg x r (singular z) = -2 * log (max r ‖(x:ℂ)-z‖) := by
  have h : CircleIntegrable (fun w => log ‖w-z‖) x r := circleIntegrable_log_norm_sub_const _
  have e := reflection h
  rw [log_avg hr] at e
  unfold avg at *
  simp only [singular,intervalIntegral.integral_neg,mul_neg,neg_mul]
  exact congrArg Neg.neg e

theorem real_log_avg (x y : ℝ) (hr : 0 < r) :
    avg x r (fun w => log ‖(y:ℂ)-w‖) = log (max r |x-y|) := by
  have h := singular_avg x hr y
  have he : singular y = fun w => -2 * log ‖(y:ℂ)-w‖ := by
    funext w
    have hc : ‖conj w - y‖ = ‖w - y‖ := by simpa using Complex.norm_conj (w - y)
    rw [singular,hc,norm_sub_rev w];ring
  rw [he,avg_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) h

def truncated (y s : ℝ) (z : ℂ) := log (max s ‖(y:ℂ)-z‖)

theorem good_cont {f : ℂ → ℝ} (h : Continuous f) (x r : ℝ) : Good x r f :=
  (h.comp (continuous_circleMap x r)).intervalIntegrable _ _

theorem good_trunc (x r y : ℝ) (hs : 0 < s) : Good x r (truncated y s) := by
  unfold truncated
  apply good_cont
  exact Continuous.log (by fun_prop) (fun _ => (hs.trans_le (le_max_left _ _)).ne')

theorem avg_trunc_lower (x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    log (max r |x-y|) ≤ avg x r (truncated y s) := by
  rw [← real_log_avg x y hr]
  have h : Good x r (fun w => log ‖(y:ℂ)-w‖) := by
    simp_rw [norm_sub_rev (y:ℂ)]
    exact half_good (circleIntegrable_log_norm_sub_const _)
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
  apply integral_mono_ae h.1 (good_trunc x r y hs).1
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ π from by simpa only [ae_iff,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ := volume) π)),
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hn : (y:ℂ) ≠ circleMap x r t := by
    have hi : 0 < (circleMap x r t).im := by
      simp [circleMap,Complex.exp_ofReal_mul_I_im]
      exact mul_pos hr (sin_pos_of_pos_of_lt_pi ht'.1 (lt_of_le_of_ne ht'.2 ht))
    intro he
    rw [← he,Complex.ofReal_im] at hi
    exact lt_irrefl _ hi
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (le_max_right _ _)

theorem avg_trunc_exact (hr : 0 < r) (h : r+s ≤ |x-y|) :
    avg x r (truncated y s) = log (max r |x-y|) := by
  rw [← real_log_avg x y hr]
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have htri := dist_triangle (x:ℂ) (circleMap x r t) y
  simp only [dist_eq_norm] at htri
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    norm_sub_rev (x:ℂ),radius x t hr,norm_sub_rev _ (y:ℂ)] at htri
  simp only [truncated]
  rw [max_eq_right (by linarith : s ≤ ‖(y:ℂ)-circleMap x r t‖)]

theorem avg_trunc_same (x s : ℝ) (hr : 0 < r) :
    avg x r (truncated x s) = log (max s r) := by
  rw [← avg_const x r (log (max s r))]
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [truncated]
  rw [norm_sub_rev,radius x t hr]

/-- The one-point correction for the GFF pinned on the unit semicircle. -/
def pin (z : ℂ) := 2 * log (max 1 ‖z‖)

theorem pin_cont : Continuous pin := by
  unfold pin
  exact continuous_const.mul (Continuous.log (by fun_prop)
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'))

/-- A common formula for the unit semicircle pinning and for continuous
changes of the one-point correction. -/
def kernel (d : ℂ → ℝ) (z w : ℂ) := (singular z w + d z) + d w

theorem pinned_eq : CayleyKernel.pinned = kernel pin := by
  funext z w
  unfold CayleyKernel.pinned kernel singular pin
  rw [norm_sub_rev z w,norm_sub_rev z (conj w)]
  ring

variable {d : ℂ → ℝ}

theorem first_avg (hd : Continuous d) (y : ℝ) (hs : 0 < s) (z : ℂ) :
    avg y s (kernel d z) = (-2 * truncated y s z + d z) + avg y s d := by
  unfold kernel
  rw [avg_add ((good_singular y s z).add (good_const y s (d z))) (good_cont hd y s),
    avg_add (good_singular y s z) (good_const y s (d z)),avg_const,singular_avg y hs]
  rfl

def paired (d : ℂ → ℝ) (x r y s : ℝ) := avg x r fun z => avg y s (kernel d z)

theorem paired_eq (hd : Continuous d) (x r y : ℝ) (hs : 0 < s) :
    paired d x r y s =
      -2 * avg x r (truncated y s) + avg x r d + avg y s d := by
  unfold paired
  simp_rw [first_avg hd y hs]
  have h := (good_trunc x r y hs).mul (-2)
  rw [avg_add (h.add (good_cont hd x r)) (good_const x r (avg y s d)),
    avg_add h (good_cont hd x r), avg_const,avg_mul]

theorem paired_same (hd : Continuous d) (x : ℝ) (hr : 0 < r) (hs : 0 < s) :
    paired d x r x s = -2 * log (max s r) + avg x r d + avg x s d := by
  rw [paired_eq hd x r x hs, avg_trunc_same x s hr]

theorem paired_exact (hd : Continuous d) (hr : 0 < r) (hs : 0 < s) (h : r+s ≤ |x-y|) :
    paired d x r y s = -2 * log |x-y| + avg x r d + avg y s d := by
  rw [paired_eq hd x r y hs, avg_trunc_exact hr h, max_eq_right (by linarith : r ≤ |x-y|)]

theorem paired_upper (hd : Continuous d) (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y) :
    paired d x r y s ≤ -2 * log |x-y| + avg x r d + avg y s d := by
  rw [paired_eq hd x r y hs]
  have ht := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne)) (le_max_right r |x-y|)
  linarith only [ht, avg_trunc_lower x y hr hs]

theorem avg_congr (h : ∀ t ∈ Set.Icc (0:ℝ) π, f (circleMap x r t) = g (circleMap x r t)) :
    avg x r f = avg x r g := by
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le pi_pos.le]
  exact h

theorem pin_inside (h : |x|+r ≤ 1) (hr : 0 < r) : avg x r pin = 0 := by
  rw [← avg_const x r 0]
  apply avg_congr
  intro t _
  have hb : ‖circleMap x r t‖ ≤ 1 := by
    have ha := dist_triangle (circleMap x r t) (x:ℂ) 0
    simp only [dist_eq_norm] at ha
    rw [sub_zero,sub_zero,radius x t hr,Complex.norm_real,Real.norm_eq_abs] at ha
    linarith
  simp [pin,max_eq_left hb]

/-- Check the zero average on the pinning semicircle directly, even at a pole. -/
theorem unit_semicircle (z : ℂ) : avg 0 1 (CayleyKernel.pinned z) = 0 := by
  rw [pinned_eq, first_avg pin_cont 0 one_pos, pin_inside (by norm_num) one_pos]
  simp [truncated,pin]

theorem concentric (x : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : |x| + max s r ≤ 1) :
    avg x r (fun z => avg x s (CayleyKernel.pinned z)) = -2 * log (max s r) := by
  rw [pinned_eq]
  change paired pin x r x s = _
  rw [paired_same pin_cont x hr hs, pin_inside (by linarith [le_max_right s r]) hr,
    pin_inside (by linarith [le_max_left s r]) hs, add_zero,add_zero]

theorem log_lip {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) : log u - log v ≤ |u-v| := by
  have u0 := zero_lt_one.trans_le hu
  have v0 := zero_lt_one.trans_le hv
  rw [← log_div u0.ne' v0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos u0 v0)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ v0]
  nlinarith [le_abs_self (u-v),abs_nonneg (u-v)]

theorem pin_lip (z w : ℂ) : pin z - pin w ≤ 2 * ‖z-w‖ := by
  unfold pin
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (log_lip (le_max_left _ _) (le_max_left _ _)).trans ?_
  have h := abs_norm_sub_norm_le z w
  rw [abs_le] at h ⊢
  have hn := norm_nonneg (z-w)
  grind

theorem avg_pin_error (x : ℝ) (hr : 0 < r) : |avg x r pin - pin x| ≤ 2*r := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [← avg_const x r (-(2*r) + pin x)]
    apply avg_mono (good_const _ _ _) (good_cont pin_cont _ _)
    intro t _
    have h := pin_lip x (circleMap x r t)
    rw [norm_sub_rev, radius x t hr] at h
    linarith
  · rw [← avg_const x r (2*r + pin x)]
    apply avg_mono (good_cont pin_cont _ _) (good_const _ _ _)
    intro t _
    have h := pin_lip (circleMap x r t) x
    rw [radius x t hr] at h
    linarith


/-- Iterated semicircle integral of exactly the kernel in CayleyKernel. -/
def covariance (x r y s : ℝ) :=
  avg x r fun z => avg y s (CayleyKernel.pinned z)

theorem covariance_eq (x r y s : ℝ) : covariance x r y s = paired pin x r y s := by
  rw [covariance,pinned_eq]; rfl

theorem boundary (x y : ℝ) :
    CayleyKernel.pinned x y = -2 * log |x-y| + pin x + pin y := by
  simp only [CayleyKernel.pinned,Complex.conj_ofReal,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,pin]
  ring

theorem covariance_same_error (x : ℝ) (hr : 0 < r) (hs : 0 < s) :
    |covariance x r x s - (-2 * log (max s r) + 2 * pin x)| ≤ 2 * (r+s) := by
  rw [covariance_eq,paired_same pin_cont x hr hs,abs_le]
  have ha := abs_le.mp (avg_pin_error x hr)
  have hb := abs_le.mp (avg_pin_error x hs)
  constructor <;> linarith

theorem covariance_error (hr : 0 < r) (hs : 0 < s) (h : r+s ≤ |x-y|) :
    |covariance x r y s - CayleyKernel.pinned x y| ≤ 2 * (r+s) := by
  rw [covariance_eq,paired_exact pin_cont hr hs h,boundary,abs_le]
  have ha := abs_le.mp (avg_pin_error x hr)
  have hb := abs_le.mp (avg_pin_error y hs)
  constructor <;> linarith

/-- The upper bound also holds when the semicircles intersect. -/
theorem covariance_upper (hr : 0 < r) (hs : 0 < s) (hne : x ≠ y) :
    covariance x r y s ≤ CayleyKernel.pinned x y + 2 * (r+s) := by
  rw [covariance_eq,boundary]
  linarith only [paired_upper pin_cont hr hs hne,le_of_abs_le (avg_pin_error x hr),
    le_of_abs_le (avg_pin_error y hs)]

theorem covariance_limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) (hv : Tendsto v l (𝓝[>] 0)) (hne : x ≠ y) :
    Tendsto (fun i => covariance x (u i) y (v i)) l (𝓝 (CayleyKernel.pinned x y)) := by
  have ht : Tendsto (fun i => u i + v i) l (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp hu).1.add (tendsto_nhdsWithin_iff.mp hv).1
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h2 : Tendsto (fun i => 2 * (u i + v i)) l (𝓝 0) := by
    simpa using ht.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ h2
  filter_upwards [hu.eventually self_mem_nhdsWithin, hv.eventually self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne)))] with i hi hj hl
  rw [Real.dist_eq]
  exact covariance_error hi hj (le_of_lt hl)

/-- Uniform domination by the boundary Riesz kernel on a compact interval. -/
theorem wick_upper {R : ℝ} (a : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hr : 0 < r) (hs : 0 < s) (hsmall : r+s ≤ 2) (hne : x ≠ y) :
    exp (a^2 / 4 * covariance x r y s) ≤
      exp (a^2 * (log (max 1 R) + 1)) * |x-y| ^ (-(a^2/2)) := by
  have hp (w : ℝ) (hw : |w| ≤ R) : pin w ≤ 2 * log (max 1 R) := by
    rw [pin,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (max_le_max le_rfl hw))
      (by norm_num)
  have h := covariance_upper hr hs hne
  rw [boundary] at h
  have he : covariance x r y s ≤ -2 * log |x-y| + 4 * (log (max 1 R)+1) := by
    linarith only [h,hp x hx,hp y hy,hsmall]
  rw [Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)),← exp_add,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a^2/4)).trans_eq (by ring)

end DiskDet.Semicircle
end
