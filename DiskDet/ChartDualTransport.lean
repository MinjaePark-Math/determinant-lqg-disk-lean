import DiskDet.DiskChartGroup
import DiskDet.LocalDual
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! ## ChartTestTransport -/
section
/-!
# Test functions under a change of disk chart

A test density transforms by the square of the norm of the complex
derivative. We use zero extension, so possible poles outside the disk
do not contribute. Both the scalar and density transforms have support
in one fixed larger stage for every test in a given stage.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart Sobolev
set_option maxHeartbeats 600000
open InnerProductSpace

def weighted (p q : Triple) (w : ℂ → ℝ) (f : Test) : ℂ → ℝ :=
  D.indicator (fun z => w z * f.val (normalize p q z))

theorem weighted_support (p q : Triple) (w : ℂ → ℝ) (f : Test) :
    tsupport (weighted p q w f) ⊆ normalize q p '' tsupport f.val := by
  have h : IsCompact (normalize q p '' tsupport f.val) :=
    (compact f).image_of_continuousOn
      ((chart_continuous q p).mono ((inside f).trans ball_subset_closedBall))
  apply closure_minimal _ h.isClosed
  intro z hz
  change weighted p q w f z ≠ 0 at hz
  by_cases hd : z ∈ D
  · rw [weighted,indicator_of_mem hd] at hz
    exact ⟨normalize p q z, subset_tsupport _ (right_ne_zero_of_mul hz),
      normalize_inverse p q (mem_ball_zero_iff.mp hd).le⟩
  · exact False.elim (hz (indicator_of_notMem hd _))

theorem weighted_inside (p q : Triple) (w : ℂ → ℝ) (f : Test) :
    tsupport (weighted p q w f) ⊆ D :=
  (weighted_support p q w f).trans (image_subset_iff.mpr fun _ h =>
    auto_map q p (inside f h))

theorem weighted_smooth (p q : Triple) {w : ℂ → ℝ} (hw : ContDiffOn ℝ ∞ w D) (f : Test) :
    ContDiff ℝ ∞ (weighted p q w f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ D
  · have hn : ContDiffOn ℝ ∞ (normalize p q) D :=
      ((differentiableOn_normalize p q).contDiffOn isOpen_ball).restrict_scalars ℝ
    have hd := isOpen_ball.mem_nhds hx
    apply ((hw.contDiffAt hd).mul ((smooth f).contDiffAt.comp x (hn.contDiffAt hd))).congr_of_eventuallyEq
    filter_upwards [hd] with z hz
    exact indicator_of_mem hz _
  · have h : x ∉ tsupport (weighted p q w f) := fun hs => hx (weighted_inside p q w f hs)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

def testMap (p q : Triple) {w : ℂ → ℝ} (hw : ContDiffOn ℝ ∞ w D) : Test →ₗ[ℝ] Test where
  toFun f := ⟨weighted p q w f,weighted_smooth p q hw f,weighted_inside p q w f⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    change weighted p q w (f+g) z = weighted p q w f z + weighted p q w g z
    by_cases hz : z ∈ D <;> simp [weighted,hz,mul_add]
  map_smul' a f := by
    apply Subtype.ext
    funext z
    change weighted p q w (a • f) z = a * weighted p q w f z
    by_cases hz : z ∈ D <;> simp [weighted,hz,mul_left_comm]

def scalarTest (p q : Triple) : Test →ₗ[ℝ] Test :=
  testMap p q (w := fun _ => 1) contDiffOn_const

theorem jac_smooth (p q : Triple) :
    ContDiffOn ℝ ∞ (fun z => ‖deriv (normalize p q) z‖ ^ 2) D := by
  have hd : ContDiffOn ℝ ∞ (deriv (normalize p q)) D :=
    (((differentiableOn_normalize p q).deriv isOpen_ball).contDiffOn isOpen_ball).restrict_scalars ℝ
  exact fun z hz => ((hd.contDiffAt (isOpen_ball.mem_nhds hz)).norm_sq ℝ).contDiffWithinAt

def densityTest (p q : Triple) : Test →ₗ[ℝ] Test := testMap p q (jac_smooth p q)

theorem density_eval (p q : Triple) (f : Test) {x : ℂ} (hx : x ∈ D) :
    (densityTest p q f).val x = ‖deriv (normalize p q) x‖ ^ 2 * f.val (normalize p q x) :=
  indicator_of_mem hx (fun y => ‖deriv (normalize p q) y‖ ^ 2 * f.val (normalize p q y))

theorem scalar_eval (p q : Triple) (f : Test) {x : ℂ} (hx : x ∈ D) :
    (scalarTest p q f).val x = f.val (normalize p q x) :=
  (indicator_of_mem hx (fun y => 1 * f.val (normalize p q y))).trans (one_mul _)

theorem real_jacobian (p q : Triple) {x : ℂ} (hx : x ∈ D) :
    (fderiv ℝ (normalize p q) x).det = ‖deriv (normalize p q) x‖ ^ 2 := by
  have hd := ((differentiableOn_normalize p q).differentiableAt (isOpen_ball.mem_nhds hx))
  rw [(hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    ← Complex.normSq_eq_norm_sq,← Algebra.norm_complex_apply,Algebra.norm_apply]
  change LinearMap.det _ = LinearMap.det _
  apply congrArg (fun L : ℂ →ₗ[ℝ] ℂ => LinearMap.det L)
  apply LinearMap.ext
  intro z
  exact mul_comm z _

theorem disk_image (p q : Triple) : normalize p q '' D = D := by
  refine Subset.antisymm (image_subset_iff.mpr (auto_map p q)) ?_
  intro z hz
  exact ⟨_, auto_map q p hz,normalize_inverse q p (mem_ball_zero_iff.mp hz).le⟩

theorem change_disk (p q : Triple) (F : ℂ → ℝ) :
    (∫ x in D, F x) = ∫ x in D, ‖deriv (normalize p q) x‖ ^ 2 * F (normalize p q x) := by
  have hj : InjOn (normalize p q) D := fun _ hx _ hy =>
    chart_inj p q (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hy).le
  have hd : ∀ x ∈ D, HasFDerivWithinAt (normalize p q) (fderiv ℝ (normalize p q) x) D x :=
    fun x hx => (((differentiableOn_normalize p q).differentiableAt
      (isOpen_ball.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hd hj F
  rw [disk_image] at h
  refine h.trans (setIntegral_congr_fun measurableSet_ball ?_)
  intro x hx
  dsimp only
  rw [real_jacobian p q hx,abs_of_nonneg (sq_nonneg _),smul_eq_mul]

theorem test_change (p q : Triple) (f : Test) (F : ℂ → ℝ) :
    (∫ x in D, F x * (densityTest p q f).val x) =
      ∫ x in D, F (normalize q p x) * f.val x := by
  rw [change_disk p q (fun x => F (normalize q p x) * f.val x)]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [density_eval p q f hx,normalize_inverse p q (mem_ball_zero_iff.mp hx).le,mul_left_comm]

theorem test_constant (p q : Triple) (f : Test) :
    localRead (densityTest p q f) (localCode oneImage) = localRead f (localCode oneImage) := by
  rw [localRead_code,localRead_code,oneImage,read_plane,read_plane]
  exact test_change p q f (fun _ => 1)

theorem tests_ext {f g : Test} (h : EqOn f.val g.val D) : f = g := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ D
  · exact h hz
  · rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (inside f hs)),
      image_eq_zero_of_notMem_tsupport (fun hs => hz (inside g hs))]

theorem density_comp (p q r s : Triple) (f : Test) :
    densityTest r s (densityTest p q f) = densityTest r (act p q s) f := by
  apply tests_ext
  intro x hx
  have hy := auto_map r s hx
  have he : (normalize p q ∘ normalize r s) =ᶠ[𝓝 x] normalize r (act p q s) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact compose p q r s (mem_ball_zero_iff.mp hz).le
  rw [density_eval _ _ _ hx,density_eval _ _ _ hy,density_eval _ _ _ hx,
    compose p q r s (mem_ball_zero_iff.mp hx).le,← he.deriv_eq,
    deriv_comp x ((differentiableOn_normalize p q).differentiableAt (isOpen_ball.mem_nhds hy))
      ((differentiableOn_normalize r s).differentiableAt (isOpen_ball.mem_nhds hx)), norm_mul]
  ring

theorem density_self (p : Triple) (f : Test) : densityTest p p f = f := by
  apply tests_ext
  intro x hx
  have he : normalize p p =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact same p (mem_ball_zero_iff.mp hz).le
  rw [density_eval p p _ hx,he.deriv_eq,he.eq_of_nhds]
  simp

theorem density_inverse (p q : Triple) (f : Test) :
    densityTest q p (densityTest p q f) = f := by
  rw [density_comp,act_source,density_self]

/-- The support bound is uniform over all weights and all tests at level n. -/
theorem transport_stage (p q : Triple) (n : ℕ) :
    ∃ m, ∀ (f : Test), tsupport f.val ⊆ ball 0 (localRadius n) →
      ∀ w, tsupport (weighted p q w f) ⊆ ball 0 (localRadius m) := by
  let K := closedBall (0 : ℂ) (localRadius n)
  have hd : K ⊆ D := closedBall_subset_ball (localRadius_lt_one n)
  have hK : IsCompact (normalize q p '' K) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chart_continuous q p).mono (hd.trans ball_subset_closedBall))
  have ne : (normalize q p '' K).Nonempty :=
    (nonempty_closedBall.mpr (localRadius_pos n).le).image _
  obtain ⟨x,⟨y,hy,rfl⟩,hm⟩ := hK.exists_isMaxOn ne continuous_norm.continuousOn
  obtain ⟨m,h⟩ := (localRadius_limit.eventually_const_lt
    (mem_ball_zero_iff.mp (auto_map q p (hd hy)))).exists
  refine ⟨m, fun f hf w z hz => mem_ball_zero_iff.mpr ((hm ?_).trans_lt h)⟩
  exact image_mono (hf.trans ball_subset_closedBall) (weighted_support p q w f hz)


open Complex

theorem dir_scalar (p q : Triple) (f : Test) (v : ℂ) {x : ℂ} (hx : x ∈ D) :
    (dir v (scalarTest p q f)).val x =
      fderiv ℝ f.val (normalize p q x) (v * deriv (normalize p q) x) := by
  have he : (scalarTest p q f).val =ᶠ[𝓝 x] f.val ∘ normalize p q := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact scalar_eval p q f hz
  have hd := (differentiableOn_normalize p q).differentiableAt (isOpen_ball.mem_nhds hx)
  change fderiv ℝ (scalarTest p q f).val x v = _
  rw [he.fderiv_eq,fderiv_comp x ((smooth f).differentiable (by simp) _) (hd.restrictScalars ℝ),
    (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem dir2_scalar (p q : Triple) (f : Test) (v : ℂ) {x : ℂ} (hx : x ∈ D) :
    (dir v (dir v (scalarTest p q f))).val x =
      fderiv ℝ f.val (normalize p q x) (v * (v * deriv (deriv (normalize p q)) x)) +
      fderiv ℝ (fderiv ℝ f.val) (normalize p q x)
        (v * deriv (normalize p q) x) (v * deriv (normalize p q) x) := by
  have hd := (differentiableOn_normalize p q).differentiableAt (isOpen_ball.mem_nhds hx)
  have he := ((differentiableOn_normalize p q).deriv isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds hx)
  have hf := ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) (normalize p q x)
  have hg := he.hasDerivAt.const_mul v
  have h : (dir v (scalarTest p q f)).val =ᶠ[𝓝 x]
      fun z => ((fderiv ℝ f.val ∘ normalize p q) z) (v * deriv (normalize p q) z) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact dir_scalar p q f v hz
  change fderiv ℝ (dir v (scalarTest p q f)).val x v = _
  rw [h.fderiv_eq,fderiv_clm_apply (hf.comp x (hd.restrictScalars ℝ))
      (hg.differentiableAt.restrictScalars ℝ),fderiv_comp x hf (hd.restrictScalars ℝ),
      (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      (hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem trace_scale (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    B a a + B (I * a) (I * a) = ‖a‖ ^ 2 * (B 1 1 + B I I) := by
  have ea : a.re • (1 : ℂ) + a.im • I = a := by
    rw [real_smul,real_smul,mul_one,re_add_im]
  have ei : (-a.im) • (1 : ℂ) + a.re • I = I * a := by
    rw [real_smul,real_smul,mul_one,ofReal_neg]
    conv => rhs; rw [← re_add_im a,mul_add,mul_left_comm I (a.im : ℂ),I_mul_I]
    ring
  rw [← normSq_eq_norm_sq,normSq_apply,← ei]
  conv => lhs; lhs; rw [← ea]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem dir2_eval (v : ℂ) (f : Test) (x : ℂ) :
    (dir v (dir v f)).val x = fderiv ℝ (fderiv ℝ f.val) x v v := by
  have hd := ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  change fderiv ℝ (fun z => fderiv ℝ f.val z v) x v = _
  rw [fderiv_clm_apply (hd x) (differentiableAt_const (c := v))]
  simp

/-- Covariance for the actual test operator used to define LocalHarmonic. -/
theorem laplace_transport (p q : Triple) (f : Test) :
    negativeLap (scalarTest p q f) = densityTest p q (negativeLap f) := by
  apply tests_ext
  intro x hx
  rw [density_eval _ _ _ hx]
  change -((dir 1 (dir 1 (scalarTest p q f))).val x +
    (dir I (dir I (scalarTest p q f))).val x) =
    _ * (-((dir 1 (dir 1 f)).val _ + (dir I (dir I f)).val _))
  rw [dir2_scalar p q f 1 hx,dir2_scalar p q f I hx,dir2_eval,dir2_eval,
    ← mul_assoc I I,I_mul_I,neg_one_mul,map_neg,one_mul,one_mul,one_mul]
  have ht := trace_scale (fderiv ℝ (fderiv ℝ f.val) (normalize p q x)) (deriv (normalize p q) x)
  linarith


/-- Conformal invariance with the project's 1/(2π) Dirichlet normalization. -/
theorem scalar_energy (p q : Triple) (f g : Test) :
    ⟪into (scalarTest p q f),into (scalarTest p q g)⟫_ℝ = ⟪into f,into g⟫_ℝ := by
  rw [← coefficient_bulk,← coefficient_bulk,← plane_values,← plane_values]
  simp only [coefficient,ContinuousLinearMap.smul_apply,smul_eq_mul,read_plane,
    laplace_transport,test_change]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  dsimp only
  rw [scalar_eval p q f (auto_map q p hx),normalize_inverse q p (mem_ball_zero_iff.mp hx).le]

theorem scalar_norm (p q : Triple) (f : Test) :
    ‖into (scalarTest p q f)‖ = ‖into f‖ := by
  have h := scalar_energy p q f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end DiskDet.TripleAction

end
end

/-! ## ChartDualTransport -/
section
/-! # Bounded transport and its transpose on the local dual -/

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped ContDiff InnerProductSpace
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart Sobolev
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

theorem analytic_closed (p q : Triple) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (normalize p q) z := by
  have hg (s : Triple) : 0 < MobiusChart.gap s := sub_pos.mpr s.property.2.2.2.2.2
  have hk : 0 < scale p q := div_pos (hg q) (hg p)
  unfold MobiusChart.normalize diskMap
  apply AnalyticAt.div _ _ (den_ne_on_closed_disk p.property.1 hk (mem_closedBall_zero_iff.mp hz))
  · unfold num mid
    fun_prop
  · unfold den mid
    fun_prop

def jacWeight (p q : Triple) (x : ℂ) := ‖deriv (normalize p q) x‖ ^ 2

theorem jac_regular (p q : Triple) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ (jacWeight p q) z :=
  ((analytic_closed p q hz).deriv.contDiffAt.restrict_scalars ℝ).norm_sq ℝ

theorem jac_bounds (p q : Triple) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ D, ‖jacWeight p q z‖ ≤ A ∧
      ‖fderiv ℝ (jacWeight p q) z‖ ≤ B := by
  have hc := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := jacWeight p q)
    (fun z hz => (jac_regular p q hz).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ (jacWeight p q))
    (fun z hz => ((jac_regular p q hz).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  exact ⟨A,B,(norm_nonneg _).trans (hA _ h0),(norm_nonneg _).trans (hB _ h0),
    fun z hz => ⟨hA z (ball_subset_closedBall hz),hB z (ball_subset_closedBall hz)⟩⟩

theorem grad_norm (f : Test) (z : ℂ) :
    ‖gradient f.val z‖ = ‖fderiv ℝ f.val z‖ := (toDual ℝ ℂ).symm.norm_map _

theorem grad_estimate (p q : Triple) (f : Test) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ z ∈ D, ‖jacWeight p q z‖ ≤ A ∧ ‖fderiv ℝ (jacWeight p q) z‖ ≤ B) (z : ℂ) :
    ‖gradient (densityTest p q f).val z‖ ≤ A * ‖gradient (scalarTest p q f).val z‖ +
      B * ‖(scalarTest p q f).val z‖ := by
  rw [grad_norm,grad_norm]
  by_cases hz : z ∈ D
  · have he : (densityTest p q f).val =ᶠ[𝓝 z]
        fun y => jacWeight p q y * (scalarTest p q f).val y := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      rw [density_eval p q f hy,scalar_eval p q f hy]
      rfl
    rw [he.fderiv_eq,fderiv_fun_mul
      ((jac_regular p q (ball_subset_closedBall hz)).differentiableAt (by simp))
      ((smooth _).differentiable (by simp) z)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_comm ‖(scalarTest p q f).val z‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (h z hz).1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (h z hz).2 (norm_nonneg _))
  · rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (inside _ hs)),norm_zero]
    positivity


theorem grad_L2_estimate (p q : Triple) (f : Test) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ z ∈ D, ‖jacWeight p q z‖ ≤ A ∧ ‖fderiv ℝ (jacWeight p q) z‖ ≤ B) :
    ‖gradients (densityTest p q f)‖ ≤ (A + B * pc) * ‖gradients (scalarTest p q f)‖ := by
  let g := scalarTest p q f
  have hv := (smooth g).continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) (compact g)
  let U : Plain := (grad_mem g).norm.toLp _
  let V : Plain := hv.norm.toLp _
  have hn : ‖U‖ = ‖gradients g‖ := by
    change ‖(grad_mem g).norm.toLp _‖ = ‖(grad_mem g).toLp _‖
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm]
  have hm : ‖V‖ = ‖values g‖ := by
    change ‖hv.norm.toLp _‖ = ‖hv.toLp _‖
    rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm]
  have h1 : ‖gradients (densityTest p q f)‖ ≤ ‖A • U + B • V‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(grad_mem (densityTest p q f)).coeFn_toLp,Lp.coeFn_add (A • U) (B • V),
      Lp.coeFn_smul A U,Lp.coeFn_smul B V,(grad_mem g).norm.coeFn_toLp,hv.norm.coeFn_toLp]
      with z hz he hA hB hu hv'
    change ‖(grad_mem (densityTest p q f)).toLp _ z‖ ≤ _
    rw [hz,he,Pi.add_apply,hA,hB,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    change U z = _ at hu
    change V z = _ at hv'
    rw [hu,hv',Real.norm_eq_abs]
    exact (grad_estimate p q f ha hb h z).trans (le_abs_self _)
  refine h1.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,hn,hm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (poincare g) hb)

theorem density_bound (p q : Triple) :
    ∃ C : ℝ, ∀ f : Test, ‖into (densityTest p q f)‖ ≤ C * ‖into f‖ := by
  obtain ⟨A,B,ha,hb,h⟩ := jac_bounds p q
  refine ⟨A + B * pc, fun f => ?_⟩
  rw [← scalar_norm p q f]
  change ‖factor • gradients (densityTest p q f)‖ ≤ _ * ‖factor • gradients (scalarTest p q f)‖
  rw [norm_smul,norm_smul,mul_left_comm (A + B * pc)]
  exact mul_le_mul_of_nonneg_left (grad_L2_estimate p q f ha hb h) (norm_nonneg _)


/-- Descend to the gradient range first, then complete. -/
theorem extend_test {M : Test →ₗ[ℝ] Test} {C : ℝ}
    (h : ∀ f, ‖into (M f)‖ ≤ C * ‖into f‖) :
    ∃ A : H0 →L[ℝ] H0, ∀ f, A (into f) = into (M f) := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective normalized.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,f,rfl⟩; exact ⟨f,rfl⟩))
  have he (x : G₀) : into (r x) = inc x := congrArg inc (LinearMap.congr_fun hr x)
  let R : G₀ →L[ℝ] H0 := (into.comp (M.comp r)).mkContinuous C (by
    intro x
    change ‖into (M (r x))‖ ≤ _
    exact (h (r x)).trans (by rw [he]; exact le_rfl))
  refine ⟨R.extend inc dense_inc iso_inc.isUniformInducing, fun f => ?_⟩
  change R.extend inc dense_inc iso_inc.isUniformInducing (inc (normalized.rangeRestrict f)) = _
  rw [ContinuousLinearMap.extend_eq]
  change into (M (r (normalized.rangeRestrict f))) = _
  rw [← sub_eq_zero,← map_sub,← map_sub]
  apply norm_le_zero_iff.mp
  refine (h _).trans ?_
  rw [map_sub,he,show inc (normalized.rangeRestrict f) = into f from rfl,sub_self,norm_zero,mul_zero]

def onDensity (p q : Triple) : H0 →L[ℝ] H0 :=
  (extend_test (density_bound p q).choose_spec).choose

theorem onDensity_into (p q : Triple) (f : Test) :
    onDensity p q (into f) = into (densityTest p q f) :=
  (extend_test (density_bound p q).choose_spec).choose_spec f

def onScalar (p q : Triple) : H0 →L[ℝ] H0 :=
  (extend_test (C := 1) (M := scalarTest p q)
    (fun f => by rw [scalar_norm,one_mul])).choose

theorem onScalar_into (p q : Triple) (f : Test) :
    onScalar p q (into f) = into (scalarTest p q f) :=
  (extend_test (C := 1) (M := scalarTest p q)
    (fun g => by rw [scalar_norm,one_mul])).choose_spec f

theorem onScalar_isometry (p q : Triple) : Isometry (onScalar p q) := by
  have h : (fun x => ‖onScalar p q x‖) = (fun x : H0 => ‖x‖) := by
    apply dense_into.equalizer (onScalar p q).continuous.norm continuous_norm
    funext f
    simp only [Function.comp_apply,onScalar_into,scalar_norm]
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact congrFun h _

theorem scalar_inverse (p q : Triple) (f : Test) :
    scalarTest q p (scalarTest p q f) = f := by
  apply tests_ext
  intro z hz
  rw [scalar_eval _ _ _ hz,scalar_eval _ _ _ (auto_map q p hz),
    normalize_inverse q p (mem_ball_zero_iff.mp hz).le]

theorem onScalar_inverse (p q : Triple) (u : H0) :
    onScalar q p (onScalar p q u) = u := by
  have he : (onScalar q p) ∘ (onScalar p q) = id := by
    apply dense_into.equalizer ((onScalar q p).continuous.comp (onScalar p q).continuous) continuous_id
    funext f
    simp only [Function.comp_apply,onScalar_into,scalar_inverse,id_eq]
  exact congrFun he u

/-- The isometry used for the zero-boundary component. -/
def dirichletEquiv (p q : Triple) : H0 ≃ₗᵢ[ℝ] H0 where
  toFun := onScalar p q
  invFun := onScalar q p
  left_inv := onScalar_inverse p q
  right_inv := onScalar_inverse q p
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' x := by simpa using (onScalar_isometry p q).dist_eq x 0

theorem stage_ext {n : ℕ} {u v : H0} (hu : u ∈ localStage n) (hv : v ∈ localStage n)
    (h : ∀ f : Test, tsupport f.val ⊆ ball 0 (localRadius n) →
      ⟪into f,u⟫_ℝ = ⟪into f,v⟫_ℝ) : u = v := by
  let L : H0 →L[ℝ] ℝ := innerSL ℝ (u-v)
  have hl : localStage n ≤ LinearMap.ker L := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (ContinuousLinearMap.isClosed_ker L)
    rintro _ ⟨f,hf,rfl⟩
    change ⟪u-v, into f⟫_ℝ = 0
    rw [real_inner_comm,inner_sub_right,h f hf,sub_self]
  have hh : ⟪u-v,u-v⟫_ℝ = 0 := hl ((localStage n).sub_mem hu hv)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem dual_ext {u v : LocalDual} (h : ∀ f, localRead f u = localRead f v) : u = v := by
  apply Subtype.ext
  funext n
  apply stage_ext (localDual_mem u n) (localDual_mem v n)
  intro f hf
  rw [← localRead_eq _ _ hf,← localRead_eq _ _ hf,h]


def stagePull (p q : Triple) (n : ℕ) : LocalDual →L[ℝ] H0 :=
  (localStage n).starProjection.comp ((onDensity p q).adjoint.comp
    ((ContinuousLinearMap.proj (transport_stage p q n).choose).comp coherent.subtypeL))

theorem stagePull_mem (p q : Triple) (n : ℕ) (u : LocalDual) :
    stagePull p q n u ∈ localStage n := Submodule.starProjection_apply_mem _ _

theorem stagePull_read (p q : Triple) (n : ℕ) (u : LocalDual) (f : Test)
    (hf : tsupport f.val ⊆ ball 0 (localRadius n)) :
    ⟪into f,stagePull p q n u⟫_ℝ = localRead (densityTest p q f) u := by
  let m := (transport_stage p q n).choose
  have hs : tsupport (densityTest p q f).val ⊆ ball 0 (localRadius m) :=
    (transport_stage p q n).choose_spec f hf (jacWeight p q)
  change ⟪into f,(localStage n).starProjection ((onDensity p q).adjoint (u.val m))⟫_ℝ = _
  refine (Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into f,into_localStage f hf⟩ : localStage n) ((onDensity p q).adjoint (u.val m))).trans ?_
  change ⟪into f,(onDensity p q).adjoint (u.val m)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right,onDensity_into,localRead_eq _ _ hs]

theorem pull_coherent (p q : Triple) (u : LocalDual) :
    (fun n => stagePull p q n u) ∈ coherent := by
  intro n m h
  apply stage_ext (Submodule.starProjection_apply_mem _ _) (stagePull_mem p q n u)
  intro f hf
  refine (Submodule.inner_orthogonalProjection_eq_of_mem_left
    (⟨into f,into_localStage f hf⟩ : localStage n) (stagePull p q m u)).trans ?_
  change ⟪into f,stagePull p q m u⟫_ℝ = ⟪into f,stagePull p q n u⟫_ℝ
  rw [stagePull_read _ _ _ _ f hf,stagePull_read _ _ _ _ f
    (hf.trans (ball_subset_ball (localRadius_mono.monotone h)))]

/-- Precomposition by normalize q p on distributions. -/
def pull (p q : Triple) : LocalDual →L[ℝ] LocalDual :=
  (ContinuousLinearMap.pi (stagePull p q)).codRestrict coherent (pull_coherent p q)

theorem pull_read (p q : Triple) (u : LocalDual) (f : Test) :
    localRead f (pull p q u) = localRead (densityTest p q f) u :=
  stagePull_read p q _ u f (local_test_support f).choose_spec

theorem pull_one (p q : Triple) : pull p q (localCode oneImage) = localCode oneImage := by
  apply dual_ext
  intro f
  rw [pull_read,test_constant]

theorem pull_harmonic (p q : Triple) {u : LocalDual} (h : LocalHarmonic u) :
    LocalHarmonic (pull p q u) := by
  intro f
  rw [pull_read,← laplace_transport,h]

theorem pull_self (p : Triple) (u : LocalDual) : pull p p u = u := by
  apply dual_ext
  intro f
  rw [pull_read,density_self]

theorem pull_inverse (p q : Triple) (u : LocalDual) : pull q p (pull p q u) = u := by
  apply dual_ext
  intro f
  rw [pull_read,pull_read,density_inverse]

theorem pull_code (p q : Triple) (u : H0) :
    pull p q (localCode u) = localCode ((onDensity p q).adjoint u) := by
  apply dual_ext
  intro f
  rw [pull_read,localRead_code,localRead_code]
  change ⟪into (densityTest p q f),u⟫_ℝ = ⟪into f,(onDensity p q).adjoint u⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right,onDensity_into]


/-- The map sending u to u ∘ normalize t g is contravariant. -/
theorem pull_comp (t g k : Triple) (u : LocalDual) :
    pull k t (pull g t u) = pull (act t g k) t u := by
  have hi : Function.Injective (pull t (act t g k)) :=
    Function.LeftInverse.injective (pull_inverse t (act t g k))
  apply hi
  rw [pull_inverse]
  have h (v : LocalDual) : pull t g (pull t k v) = pull t (act t g k) v := by
    apply dual_ext
    intro f
    rw [pull_read,pull_read,pull_read,density_comp]
  rw [← h,pull_inverse,pull_inverse]

theorem pull_plane (p q : Triple) (F : ℂ → ℝ) (hf : Continuous F) (f : Test) :
    localRead f (pull p q (localCode (observe (HarmonicMass.plane F hf)))) =
      ∫ x in D, F (normalize q p x) * f.val x := by
  rw [pull_read,localRead_code,read_plane,test_change]

end DiskDet.TripleAction

end
end
