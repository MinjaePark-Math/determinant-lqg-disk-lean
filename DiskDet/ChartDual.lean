import DiskDet.DiskMultiplier
import DiskDet.FreeField

/-! # Distributional pullback under the disk automorphisms

The inverse area Jacobian acts on tests. For a distribution represented
by a function this gives precisely composition with the forward map.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
variable (c : Chart)

def jac : Multiplier where
  w z := ‖fderiv ℝ c.act z 1‖ ^ 2
  regular z hz := (((c.regular hz).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).norm_sq ℝ

theorem jac_eq {z : ℂ} (hz : z ∈ D) : c.jac.w z = ‖deriv c.act z‖ ^ 2 := by
  change ‖fderiv ℝ c.act z 1‖ ^ 2 = _
  rw [c.derivative hz,one_mul]

def pushTest (f : Test) := c.inv.jac.weight (c.inv.pull f)

theorem push_eq (f : Test) {z : ℂ} (hz : z ∈ D) :
    (c.pushTest f).val z = ‖deriv c.inv.act z‖ ^ 2 * f.val (c.inv.act z) := by
  change c.inv.jac.w z * (c.inv.pull f).val z = _
  rw [c.inv.jac_eq hz,c.inv.pull_eq f hz]

def dual : H0 →L[ℝ] H0 := (c.inv.jac.op.comp c.inv.action).adjoint

theorem read_dual (h : H0) (t : Test) : readTest t (c.dual h) = readTest (c.pushTest t) h := by
  change ⟪into t,c.dual h⟫_ℝ = ⟪into (c.pushTest t),h⟫_ℝ
  rw [dual,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply,
    action_into,Multiplier.op_into]
  rfl

theorem represents_dual {h : H0} {f : ℂ → ℝ} (hr : Represents h f) :
    Represents (c.dual h) (f ∘ c.act) := by
  intro t
  rw [read_dual,hr,c.inv.area_change (fun z => (f ∘ c.act) z * t.val z)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only [Function.comp_apply]
  rw [push_eq _ _ hz,c.right hz]
  ring

theorem eq_by_tests {u v : H0} (h : ∀ t, readTest t u = readTest t v) : u = v := by
  have he : (fun x => ⟪x,u⟫_ℝ) = (fun x => ⟪x,v⟫_ℝ) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    exact h t
  exact ext_inner_left ℝ fun x => congrFun he x

theorem dual_one : c.dual oneImage = oneImage := by
  have hr : Represents oneImage (fun _ => 1) := fun t => read_plane t _ _
  apply eq_by_tests
  intro t
  exact (c.represents_dual hr t).trans (hr t).symm

theorem dual_test (f : Test) : c.dual (observe (values f)) = observe (values (c.pull f)) := by
  have hr : Represents (observe (values f)) f.val := by
    rw [← plane_values]
    exact fun t => read_plane t _ _
  apply eq_by_tests
  intro t
  rw [c.represents_dual hr t,← plane_values (c.pull f),read_plane]
  exact setIntegral_congr_fun measurableSet_ball fun z hz => by rw [c.pull_eq f hz]; rfl

theorem intertwine (u : H0) : c.dual (observe (toL2 u)) = observe (toL2 (c.action u)) := by
  have h : (fun x => c.dual (observe (toL2 x))) = (fun x => observe (toL2 (c.action x))) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    simp only [Function.comp_apply,c.action_into,toL2_into,c.dual_test]
  exact congrFun h u

end Chart
end DiskDet.Sobolev

