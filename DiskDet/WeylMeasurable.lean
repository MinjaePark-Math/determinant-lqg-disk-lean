import DiskDet.ChartTopology
import DiskDet.ChartBulk
import DiskDet.SobolevInjection
import DiskDet.RadialCriterion

/-! # Joint Borel measurability of the Weyl action

The weak coordinates of an inverse-Jacobian test are obtained by
integrating compact functions composed with the forward automorphism.
A countable family of such coordinates separates the Riesz vectors.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart

theorem measurable_by_tests {X : Type*} [MeasurableSpace X] {f : X → H0}
    (h : ∀ t : Test, Measurable fun x => readTest t (f x)) : Measurable f := by
  obtain ⟨B⟩ := has_smooth_basis
  let b := HilbertBasis.mk B.ortho B.total.ge
  let T : H0 → ℕ → ℝ := fun v n => readTest (B.e n) v
  have hm : Measurable T := measurable_pi_lambda _ fun n => (readTest _).continuous.measurable
  have hi : Function.Injective T := by
    intro x y he
    apply b.repr.injective
    ext i
    simp only [HilbertBasis.repr_apply_apply,b,HilbertBasis.coe_mk,Function.comp_apply]
    exact congrFun he i
  exact (hm.measurableEmbedding hi).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => h (B.e n))

theorem measurable_push (t : Test) : Measurable (fun c : Chart => into (c.pushTest t)) := by
  have hi : Function.Injective embedding := energy_observation_injective
  apply (embedding.continuous.measurable.measurableEmbedding hi).measurable_comp_iff.mp
  apply measurable_by_tests
  intro f
  have he (c : Chart) : readTest f (embedding (into (c.pushTest t))) =
      ∫ z in D, f.val (c.act z) * t.val z := by
    have hr : Represents (observe (values f)) f.val := by
      rw [← plane_values]
      exact fun s => read_plane s _ _
    rw [← show readTest t (c.dual (observe (values f))) =
        ∫ z in D, f.val (c.act z) * t.val z from c.represents_dual hr t,
      read_dual]
    change ⟪into f,observe (toL2 (into (c.pushTest t)))⟫_ℝ =
      ⟪into (c.pushTest t),observe (values f)⟫_ℝ
    rw [toL2_into,real_inner_comm,pairing,real_inner_comm (observe (values f)),pairing,real_inner_comm]
  simp only [Function.comp_apply,he]
  have hm : Measurable (fun z : Chart × ℂ => f.val (z.1.act z.2) * t.val z.2) :=
    ((smooth f).continuous.measurable.comp measurable_act).mul
      ((smooth t).continuous.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable

theorem measurable_logTerm (t : Test) :
    Measurable (fun c : Chart => ∫ z in D, Real.log ‖deriv c.act z‖ * t.val z) := by
  have he (c : Chart) : (∫ z in D, Real.log ‖deriv c.act z‖ * t.val z) =
      ∫ z in D, (K z c.a - K c.a c.a / 2) * t.val z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    exact congrArg (· * t.val z)
      (log_derivative_automorphism c.hu c.ha (mem_ball_zero_iff.mp hz))
  simp_rw [he]
  have hm : Measurable (fun z : Chart × ℂ =>
      (K z.2 z.1.a - K z.1.a z.1.a / 2) * t.val z.2) := by
    have ha := cont_a.measurable
    have ht := (smooth t).continuous.measurable
    unfold K
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).measurable

theorem measurable_change : Measurable (Function.uncurry change) := by
  apply measurable_by_tests
  intro t
  change Measurable fun z : H0 × Chart => readTest t (z.2.weyl z.1)
  simp_rw [read_weyl]
  have hf : Measurable (fun z : H0 × Chart => readTest (z.2.pushTest t) z.1) :=
    (show Continuous (fun p : H0 × H0 => ⟪p.1,p.2⟫_ℝ) from
      continuous_fst.inner continuous_snd).measurable.comp
      (((measurable_push t).comp measurable_snd).prodMk measurable_fst)
  exact hf.add ((measurable_logTerm t).comp measurable_snd)

end Chart
end DiskDet.Sobolev

