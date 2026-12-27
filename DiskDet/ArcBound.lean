import DiskDet.CircleBase

/-! # An elementary small-ball bound for normalized arc length

Average the center over a piece of the upper semicircle with uniform
real part. By rotation invariance this gives exactly the original
ball probability. In the opposite order of integration the projection
onto the real axis bounds the length of every slice by twice the radius.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

def arc (y : ℂ) (r : ℝ) := {z : Boundary | ‖z.val - y‖ ≤ r}

theorem measurable_arc (y : ℂ) (r : ℝ) : MeasurableSet (arc y r) :=
  (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

theorem arc_center (y v : Boundary) (r : ℝ) : arcLaw (arc v r) = arcLaw (arc y r) := by
  obtain ⟨u,hu⟩ := CircleSupport.transitive_rotate y v
  have he : CircleSupport.rotate u ⁻¹' arc v r = arc y r := by
    ext z
    rw [← hu]
    change (‖u.val * z.val - u.val * y.val‖ ≤ r) ↔ ‖z.val - y.val‖ ≤ r
    rw [← mul_sub,norm_mul,u.property,one_mul]
  conv_lhs => rw [← (arc_rotation u).map_eq,Measure.map_apply (arc_rotation u).measurable
    (measurable_arc _ _),he]

theorem arc_bound (y : Boundary) (r : ℝ) :
    arcLaw (arc y r) ≤ ENNReal.ofReal (2 * r) := by
  let w := fun t : ℝ => (⟨t,Real.sqrt (1 - t^2)⟩ : ℂ)
  have hw : Continuous w := by
    simp only [w,Complex.mk_eq_add_mul_I]
    fun_prop
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : arcLaw (arc (w t) r) = arcLaw (arc y r) := by
    have hv : ‖w t‖ = 1 := by
      rw [Complex.norm_def]
      change Real.sqrt (t*t + Real.sqrt (1-t^2) * Real.sqrt (1-t^2)) = 1
      rw [Real.mul_self_sqrt (by nlinarith [ht.1,ht.2]),show t*t+(1-t^2)=1 by ring,Real.sqrt_one]
    exact arc_center y ⟨w t,hv⟩ r
  let E := {p : ℝ × Boundary | ‖p.2.val - w p.1‖ ≤ r}
  have hE : MeasurableSet E :=
    (isClosed_le ((continuous_subtype_val.comp continuous_snd).sub
      (hw.comp continuous_fst)).norm continuous_const).measurableSet
  calc
    arcLaw (arc y r) = ∫⁻ _t in Icc (0 : ℝ) 1, arcLaw (arc y r) := by
      rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
    _ = ((volume.restrict (Icc (0 : ℝ) 1)).prod arcLaw) E := by
      rw [Measure.prod_apply hE]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hc t ht).symm
    _ ≤ ∫⁻ _z, ENNReal.ofReal (2*r) ∂arcLaw := by
      rw [Measure.prod_apply_symm hE]
      apply lintegral_mono
      intro z
      have hs : ((fun t => (t,z)) ⁻¹' E) ⊆ Icc (z.val.re-r) (z.val.re+r) := by
        intro t ht
        have h := abs_le.mp ((Complex.abs_re_le_norm (z.val - w t)).trans ht)
        change -r ≤ z.val.re - t ∧ z.val.re - t ≤ r at h
        exact ⟨by linarith, by linarith⟩
      refine (Measure.restrict_apply_le _ _).trans ((measure_mono hs).trans ?_)
      rw [Real.volume_Icc,show z.val.re+r-(z.val.re-r)=2*r by ring]
    _ = _ := by simp

end Chart
end DiskDet.Sobolev

