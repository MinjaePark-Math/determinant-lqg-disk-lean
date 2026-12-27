import DiskDet.ChartEnergy

/-! # Smooth multipliers on the real Dirichlet space

Control by the supremum of the multiplier and its first derivative on
the closed disk suffices, using Poincaré for the lower order term.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

structure Multiplier where
  w : ℂ → ℝ
  regular : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ ∞ w z

namespace Multiplier
variable (m : Multiplier) (f : Test)

theorem smooth_mul : ContDiff ℝ ∞ (m.w * f.val) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ D
  · exact (m.regular z (mem_ball_zero_iff.mp hz).le).mul (smooth f).contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem
      (show z ∉ tsupport f.val from fun h => hz (inside f h))] with y hy
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f.val from hy),mul_zero]

def weight : Test →ₗ[ℝ] Test where
  toFun f := ⟨m.w * f.val,m.smooth_mul f,tsupport_mul_subset_right.trans (inside f)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ‖m.w z‖ ≤ C ∧ ‖fderiv ℝ m.w z‖ ≤ C := by
  have h : ContinuousOn (fun z => ‖m.w z‖ + ‖fderiv ℝ m.w z‖) (closedBall 0 1) := by
    intro z hz
    have hw := m.regular z (mem_closedBall_zero_iff.mp hz)
    exact (hw.continuousAt.norm.add ((hw.fderiv_right (m := ∞) (by simp)).continuousAt.norm)
      ).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h
  refine ⟨|C|,abs_nonneg _,fun z hz => ?_⟩
  have h' := (le_abs_self _).trans ((hC z (ball_subset_closedBall hz)).trans (le_abs_self _))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h',
    (le_add_of_nonneg_left (norm_nonneg _)).trans h'⟩

theorem gradient_estimate {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ D, ‖m.w z‖ ≤ C ∧ ‖fderiv ℝ m.w z‖ ≤ C) (z : ℂ) :
    ‖gradient (m.weight f).val z‖ ≤ C * (‖gradient f.val z‖ + ‖f.val z‖) := by
  by_cases hz : z ∈ D
  · simp only [gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (m.w * f.val) z‖ ≤ _
    rw [fderiv_mul ((m.regular z (mem_ball_zero_iff.mp hz).le).differentiableAt (by simp))
      ((smooth f).differentiable (by simp) z),mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hb z hz).1 (norm_nonneg _)
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hb z hz).2 (norm_nonneg _)
  · rw [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hz (inside (m.weight f) h)),map_zero,norm_zero]
    positivity

theorem bound : ∃ K : ℝ, ∀ f, ‖into (m.weight f)‖ ≤ K * ‖into f‖ := by
  obtain ⟨C,hC,hb⟩ := m.estimate
  refine ⟨C * (1 + pc),fun f => ?_⟩
  let u : Plain := (Lp.memLp (gradients f)).norm.toLp _
  let v : Plain := (Lp.memLp (values f)).norm.toLp _
  have hu : ‖u‖ ≤ ‖gradients f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp (gradients f)).norm.coeFn_toLp] with z hz
    change u z = _ at hz
    rw [hz,norm_norm]
  have hv : ‖v‖ ≤ ‖values f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp (values f)).norm.coeFn_toLp] with z hz
    change v z = _ at hz
    rw [hz,norm_norm]
  have hg : ‖gradients (m.weight f)‖ ≤ C * ‖u + v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_add u v,(Lp.memLp (gradients f)).norm.coeFn_toLp,
      (Lp.memLp (values f)).norm.coeFn_toLp,(grad_mem f).coeFn_toLp,
      (grad_mem (m.weight f)).coeFn_toLp,values_ae f] with z hs ha hb' hg hg' hf
    change gradients f z = _ at hg
    change gradients (m.weight f) z = _ at hg'
    change u z = _ at ha
    change v z = _ at hb'
    rw [hs,Pi.add_apply,ha,hb',hg,hg',hf,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact m.gradient_estimate f hC hb z
  have he := hg.trans (mul_le_mul_of_nonneg_left ((norm_add_le u v).trans
    (add_le_add hu (hv.trans (poincare f)))) hC)
  change ‖factor • gradients (m.weight f)‖ ≤ C * (1 + pc) * ‖factor • gradients f‖
  rw [norm_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg factor)).trans_eq (by ring)

def op : H0 →L[ℝ] H0 := (Chart.extend_test m.weight m.bound.choose_spec).choose

theorem op_into : m.op (into f) = into (m.weight f) :=
  (Chart.extend_test m.weight m.bound.choose_spec).choose_spec f

end Multiplier
end DiskDet.Sobolev

