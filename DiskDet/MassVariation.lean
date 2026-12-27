import DiskDet.ConformalMass

/-! # A supporting affine form along the conformal ray -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped RealInnerProductSpace Real

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

include hf in
theorem ray (a : ℝ) : ContDiff ℝ ∞ (fun z => a * f z) := contDiff_const.mul hf

def direction (hf : ContDiff ℝ ∞ f) : Multiplier where
  w := f
  regular _ _ := hf.contDiffAt

theorem variation_test (a b : ℝ) (x : Test) :
    ⟪resolvent (ray hf a) (into x),into x⟫ +
      2*(b-a)*⟪resolvent (ray hf a) (into x),(direction hf).op (into x)⟫ ≤
        ⟪resolvent (ray hf b) (into x),into x⟫ := by
  rw [Multiplier.op_into,test_form,test_form,test_form]
  let w (c : ℝ) (z : ℂ) := Real.exp (2*(c*f z)) * x.val z * x.val z
  let v (z : ℂ) := Real.exp (2*(a*f z)) * x.val z * (f z * x.val z)
  have hD : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hi (c) : IntegrableOn (w c) D := by
    have := (smooth x).continuous
    have := hf.continuous
    have hc : Continuous (w c) := by unfold w; fun_prop
    exact (hc.continuousOn.integrableOn_compact hD).mono_set Metric.ball_subset_closedBall
  have hv : IntegrableOn v D := by
    have := (smooth x).continuous
    have := hf.continuous
    have hc : Continuous v := by unfold v; fun_prop
    exact (hc.continuousOn.integrableOn_compact hD).mono_set Metric.ball_subset_closedBall
  change (2*π)⁻¹ * (∫ z in D, w a z) + 2*(b-a)*((2*π)⁻¹ * ∫ z in D, v z) ≤
    (2*π)⁻¹ * ∫ z in D, w b z
  rw [mul_left_comm (2*(b-a)),← mul_add,← integral_const_mul,
    ← integral_add (hi a) (hv.const_mul _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono ((hi a).add (hv.const_mul _)) (hi b)
  intro z
  simp only [Pi.add_apply,w,v]
  rw [show 2*(b*f z) = 2*(a*f z) + 2*(b-a)*f z by ring,Real.exp_add]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(b-a)*f z))
    (mul_nonneg (Real.exp_pos (2*(a*f z))).le (sq_nonneg (x.val z)))
  linarith

theorem variation (a b : ℝ) (u : H0) :
    ⟪resolvent (ray hf a) u,u⟫ +
      2*(b-a)*⟪resolvent (ray hf a) u,(direction hf).op u⟫ ≤
        ⟪resolvent (ray hf b) u,u⟫ := by
  apply dense_into.induction_on (p := fun x =>
    ⟪resolvent (ray hf a) x,x⟫ + 2*(b-a)*⟪resolvent (ray hf a) x,(direction hf).op x⟫ ≤
      ⟪resolvent (ray hf b) x,x⟫) u
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact variation_test hf a b

end DiskDet.Sobolev.Spectral

