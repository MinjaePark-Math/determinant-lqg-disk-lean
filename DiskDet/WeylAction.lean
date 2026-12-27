import DiskDet.ChartGroup
import DiskDet.ChartWeyl

/-! # The right action on the Dirichlet dual -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
variable (b c : Chart) {z : ℂ}

theorem chain (hz : z ∈ D) :
    deriv (b*c).act z = deriv b.act (c.act z) * deriv c.act z := by
  have h : (b*c).act =ᶠ[𝓝 z] b.act ∘ c.act :=
    (isOpen_ball.eventually_mem hz).mono fun _ h => act_mul b c h
  rw [h.deriv_eq,deriv_comp z (b.hol (mem_ball_zero_iff.mp (c.interior hz)).le)
    (c.hol (mem_ball_zero_iff.mp hz).le)]

theorem derivative_ne (hz : z ∈ D) : deriv c.act z ≠ 0 := by
  have h := c.inv.chain c hz
  change deriv (c⁻¹*c).act z = _ at h
  rw [inv_mul_cancel,show (1 : Chart).act = id from funext act_one,deriv_id] at h
  exact right_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)

theorem push_mul (t : Test) : (b*c).pushTest t = b.pushTest (c.pushTest t) := by
  apply Subtype.ext
  funext w
  by_cases hw : w ∈ D
  · have hi : (b*c).inv = c.inv*b.inv := mul_inv_rev b c
    rw [push_eq _ _ hw,push_eq b _ hw,push_eq c _ (b.inv.interior hw),hi,act_mul _ _ hw,
      chain _ _ hw,norm_mul,mul_pow]
    ring
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (inside _ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hw (inside _ h))]

theorem dual_mul (u : H0) : c.dual (b.dual u) = (b*c).dual u := by
  apply eq_by_tests
  intro t
  rw [read_dual,read_dual,read_dual,push_mul]

theorem log_continuous : ContinuousOn (fun w => Real.log ‖deriv c.act w‖) D := by
  apply (c.kernel_continuous.sub (continuousOn_const (c := K c.a c.a / 2))).congr
  exact fun _ hw => log_derivative_automorphism c.hu c.ha (mem_ball_zero_iff.mp hw)

theorem log_add :
    c.dual b.logDerivative + c.logDerivative = (b*c).logDerivative := by
  have hc := b.log_continuous.comp (show ContinuousOn c.act D from
    c.differentiableOn.continuousOn) c.mapsTo
  apply eq_by_tests
  intro t
  rw [map_add,c.represents_dual b.logDerivative_represents t,c.logDerivative_represents t,
    (b*c).logDerivative_represents t,
    ← integral_add (test_integrable hc t) (test_integrable c.log_continuous t)]
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  dsimp only [Function.comp_apply]
  rw [chain b c hw,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr
    (b.derivative_ne (c.interior hw))) (norm_ne_zero_iff.mpr (c.derivative_ne hw)),add_mul]

theorem weyl_mul (u : H0) : c.weyl (b.weyl u) = (b*c).weyl u := by
  rw [weyl,weyl,weyl,map_add,dual_mul,add_assoc,log_add]

theorem weyl_one (u : H0) : (1 : Chart).weyl u = u := by
  have hi : (1 : Chart).inv = 1 := inv_one
  have he : (1 : Chart).act = id := funext act_one
  apply eq_by_tests
  intro t
  have hs : (1 : Chart).pushTest t = t := by
    apply Subtype.ext
    funext w
    by_cases hw : w ∈ D
    · rw [push_eq _ _ hw,hi,he,deriv_id]
      simp
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (inside _ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hw (inside _ h))]
  rw [read_weyl,hs,he]
  simp

end Chart
end DiskDet.Sobolev

