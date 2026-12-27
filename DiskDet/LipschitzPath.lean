import DiskDet.SequenceLaw
import DiskDet.ShiftExtension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Recovering the difference of a Lipschitz function by integrating the derivative -/
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.GaussianDistance

theorem integral_derivative {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (deriv f) volume a b ∧ (∫ t in a..b, deriv f t) = f b - f a := by
  have hc := hf.continuous
  let F (h t : ℝ) := f (t+h)
  have htrans (t : ℝ) : LipschitzWith K (fun h => F h t) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [F,dist_add_left] using hf.dist_le_mul (t+x) (t+y)
  have hd : ∀ᵐ t ∂volume, t ∈ uIoc a b → HasDerivAt (fun u => F u t) (deriv f t) 0 := by
    filter_upwards [hf.ae_differentiableAt_real] with t ht _
    exact HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact ht.hasDerivAt)
  have hmeas : ∀ᶠ u in 𝓝 (0:ℝ), AEStronglyMeasurable (F u) (volume.restrict (uIoc a b)) :=
    Eventually.of_forall fun u => (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hi : IntervalIntegrable (F 0) volume a b := by
    simpa [F] using hc.intervalIntegrable a b
  have hl : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      LipschitzOnWith (Real.nnabs (K:ℝ)) (fun u => F u t) (ball 0 1) := by
    apply ae_of_all
    intro t _
    simpa using (htrans t).lipschitzOnWith (s := ball 0 1)
  obtain ⟨hint,hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := deriv f) (bound := fun _ => (K:ℝ)) zero_lt_one hmeas hi
    (aestronglyMeasurable_deriv f _) hl intervalIntegrable_const hd
  have hp (c : ℝ) : HasDerivAt (fun h => ∫ x in (0:ℝ)..c+h, f x) (f c) 0 :=
    HasDerivAt.comp_const_add c 0 (by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 c)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
  have he : (fun h => ∫ t in a..b, F h t) =
      (fun h => (∫ x in (0:ℝ)..b+h, f x) - ∫ x in (0:ℝ)..a+h, f x) := by
    funext h
    unfold F
    rw [intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  rw [he] at hderiv
  exact ⟨hint,hderiv.unique ((hp b).sub (hp a))⟩

end DiskDet.GaussianDistance

