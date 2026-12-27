import DiskDet.SemicircleTraceEnergy
import DiskDet.DiskAutomorphism

/-! # The trace estimate in the disk Dirichlet space

Pull a smooth compact disk test back to the upper half-disk and extend
it by zero across the diameter. The pole of the Cayley map never enters
the change of variables. The energy bound holds at every scale. -/
open MeasureTheory Filter Real Topology Set
open scoped ContDiff InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

def loc (x r : ℝ) (z : ℂ) := (x:ℂ) + r * z
def window (x r : ℝ) (z : ℂ) := chart (loc x r z)
def cap := D ∩ {z : ℂ | 0 < z.im}

def localTest (f : Test) (x r : ℝ) (z : ℂ) : ℝ :=
  if 0 < z.im then f.val (window x r z) else 0

variable (f : Test) (x : ℝ) {r : ℝ} (hr : 0 < r) {z : ℂ}

theorem cap_meas : MeasurableSet cap :=
  measurableSet_ball.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet

theorem loc_im (x r : ℝ) (z : ℂ) : (loc x r z).im = r * z.im := by
  simp [loc]

theorem local_zero (r : ℝ) (hz : z.im ≤ 0) : localTest f x r z = 0 := by
  rw [localTest,if_neg (not_lt.mpr hz)]

theorem local_eq {r : ℝ} (hz : 0 < z.im) :
    localTest f x r =ᶠ[𝓝 z] f.val ∘ window x r := by
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  exact if_pos hw

theorem window_boundary (x r : ℝ) (hz : z.im = 0) : ‖window x r z‖ = 1 := by
  have h : loc x r z = ((loc x r z).re : ℂ) := by
    apply Complex.ext <;> simp [loc_im,hz]
  rw [window,h,chart_real]

include hr

theorem window_smooth (hz : 0 ≤ z.im) : ContDiffAt ℂ ∞ (window x r) z := by
  have h : ContDiffAt ℂ ∞ (loc x r) z := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  exact (h.sub contDiffAt_const).div (h.add contDiffAt_const)
    (den (by rw [loc_im];exact mul_nonneg hr.le hz))

theorem local_off (hz : z.im ≤ 0) : localTest f x r =ᶠ[𝓝 z] 0 := by
  rcases hz.eq_or_lt with h|h
  · have ho : window x r z ∉ tsupport f.val := by
      intro hm
      exact (mem_ball_zero_iff.mp (inside f hm)).ne (window_boundary x r h)
    have hw := (window_smooth x hr h.ge).continuousAt
    have he := (notMem_tsupport_iff_eventuallyEq.mp ho).comp_tendsto hw
    filter_upwards [he] with w hw'
    unfold localTest
    split
    · exact hw'
    · rfl
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact local_zero f x r (le_of_lt hw)

theorem local_smooth : ContDiff ℝ ∞ (localTest f x r) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases le_or_gt w.im 0 with h|h
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (local_off f x hr h)
  · exact ((smooth f).contDiffAt.comp w
      ((window_smooth x hr h.le).restrict_scalars ℝ)).congr_of_eventuallyEq (local_eq f x h)

theorem window_inj : InjOn (window x r) cap := by
  intro z hz w hw he
  have h (u : ℂ) (hu : u ∈ cap) : CayleyKernel.f (window x r u) = loc x r u :=
    inverse_chart (by rw [loc_im];exact mul_nonneg hr.le hu.2.le)
  have ha := (h z hz).symm.trans ((congrArg CayleyKernel.f he).trans (h w hw))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel ha)

theorem window_in : window x r '' cap ⊆ D := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_ball_zero_iff.mpr (chart_lt (by rw [loc_im];exact mul_pos hr hz.2))

theorem window_deriv (hz : z ∈ cap) (v : ℂ) :
    fderiv ℝ (window x r) z v = v * deriv (window x r) z := by
  have h := (window_smooth x hr hz.2.le).differentiableAt (by simp)
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem window_det (hz : z ∈ cap) :
    (fderiv ℝ (window x r) z).det = ‖deriv (window x r) z‖ ^ 2 := by
  change LinearMap.det (fderiv ℝ (window x r) z).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,window_deriv x hr hz,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]

theorem local_grad (hz : z ∈ cap) :
    gradSize (localTest f x r) z ^ 2 ≤
      |(fderiv ℝ (window x r) z).det| • (gradSize f.val (window x r z) ^ 2) := by
  have h := ((window_smooth x hr hz.2.le).restrict_scalars ℝ).differentiableAt (by simp)
  rw [window_det x hr hz,abs_of_nonneg (sq_nonneg _),smul_eq_mul,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold gradSize
  rw [(local_eq f x hz.2).fderiv_eq,fderiv_comp z ((smooth f).differentiable (by simp) _) h]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [ContinuousLinearMap.comp_apply,window_deriv x hr hz]
  refine ((fderiv ℝ f.val _).le_opNorm _).trans ?_
  rw [norm_mul]
  exact le_of_eq (by ring)

theorem cap_energy :
    (∫ z in D, gradSize (localTest f x r) z ^ 2) ≤
      ∫ w in window x r '' cap, gradSize f.val w ^ 2 := by
  have hi : IntegrableOn (fun w => gradSize f.val w ^ 2) (window x r '' cap) :=
    (Spectral.disk_int ((gradSize_cont (smooth f)).pow 2)).mono_set (window_in x hr)
  have hd (z : ℂ) (hz : z ∈ cap) : HasFDerivWithinAt (window x r)
      (fderiv ℝ (window x r) z) cap z :=
    (((window_smooth x hr hz.2.le).restrict_scalars ℝ).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have he : (∫ z in D, gradSize (localTest f x r) z ^ 2) =
      ∫ z in cap, gradSize (localTest f x r) z ^ 2 := by
    rw [← integral_indicator measurableSet_ball,← integral_indicator cap_meas]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      by_cases hu : 0 < z.im
      · rw [indicator_of_mem (show z ∈ cap from ⟨hz,hu⟩)]
      rw [indicator_of_notMem (show z ∉ cap from fun h => hu h.2)]
      simp [gradSize,(local_off f x hr (le_of_not_gt hu)).fderiv_eq]
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ cap from fun h => hz h.1)]
  rw [he,integral_image_eq_integral_abs_det_fderiv_smul volume cap_meas hd (window_inj x hr)]
  apply integral_mono_ae ((Spectral.disk_int
    ((gradSize_cont (local_smooth f x hr)).pow 2)).mono_set inter_subset_left)
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume cap_meas hd
      (window_inj x hr) _).mp hi)
  filter_upwards [ae_restrict_mem cap_meas] with z hz
  exact local_grad f x hr hz

omit hr in
theorem energy_into :
    (∫ z in D, gradSize f.val z ^ 2) = 2 * π * ‖into f‖ ^ 2 := by
  have he : ‖gradients f‖^2 = ∫ z in D, gradSize f.val z ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards [(grad_mem f).coeFn_toLp] with z hz
      change ⟪(grad_mem f).toLp _ z,(grad_mem f).toLp _ z⟫_ℝ = _
      rw [hz,real_inner_self_eq_norm_sq]
      exact congrArg (fun t : ℝ => t^2) ((InnerProductSpace.toDual ℝ ℂ).symm.norm_map _)
    · intro z hz
      simp [gradSize,fderiv_of_notMem_tsupport ℝ (fun h => hz (inside f h))]
  rw [← he]
  change _ = 2 * π * ‖factor • gradients f‖ ^ 2
  rw [norm_smul,norm_eq_abs,abs_of_pos factor_pos,mul_pow,factor,inv_pow,
    Real.sq_sqrt (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def traceValue (x r : ℝ) (f : Test) := avg x r (f.val ∘ chart)

omit hr in
theorem trace_local : traceValue x r f = avg 0 1 (localTest f x r) := by
  unfold traceValue avg
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have ha : 0 < (circleMap ((0:ℝ):ℂ) 1 θ).im := by
    simpa [circleMap] using Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [(local_eq f x ha (r := r)).eq_of_nhds]
  simp [window,loc,circleMap]

theorem trace_bound_sq :
    traceValue x r f ^ 2 ≤ 2 * (2 * π + 1)^2 * ‖into f‖ ^ 2 := by
  have hi := Spectral.disk_int ((gradSize_cont (smooth f)).pow 2)
  have h := (cap_energy f x hr).trans
    (setIntegral_mono_set hi (ae_of_all _ fun z => sq_nonneg _)
      (ae_of_all _ fun z => @window_in x r hr z))
  rw [energy_into f] at h
  rw [trace_local f x (r := r)]
  apply le_of_mul_le_mul_left _ pi_pos
  exact (trace_energy (local_smooth f x hr) (fun z hz => local_zero f x r hz)).trans
    ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by ring)))

end DiskDet.Semicircle
end
