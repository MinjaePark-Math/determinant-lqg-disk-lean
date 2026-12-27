import DiskDet.StarKernel
import DiskDet.StarProduct

/-! # Uniform one-variable integrals at the center of a star -/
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

namespace Barrier

namespace Star

def cap (t : ℝ) := ∫⁻ z, Insert.jac (Real.sqrt (2*t)) z ∂arcLaw

theorem cap_finite {t : ℝ} (ht : 0 < t) (ht' : t < 1) : cap t ≠ ⊤ := by
  apply Insert.arc_jac (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  linarith

theorem arc_diffuse : NoAtoms arcLaw := by
  constructor
  intro y
  have he : ({y} : Set Boundary) ⊆ arc y 0 := by
    intro z hz
    rw [mem_singleton_iff] at hz
    simp [arc,hz]
  exact le_antisymm ((measure_mono he).trans ((arc_bound y 0).trans (by simp))) (zero_le _)

theorem cont_slice (k : ℕ) (y : Boundary) : Continuous (A k y) := by
  have hc := (cont_A k).comp (show Continuous (fun z : Boundary => (y,z)) from
    continuous_const.prodMk continuous_id)
  simpa only [Function.comp_def,Function.uncurry] using hc

theorem at_root {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫⁻ z, E (t * A k root z) ∂arcLaw) ≤ cap t := by
  haveI : NoAtoms arcLaw := arc_diffuse
  apply lintegral_mono_ae
  filter_upwards [Insert.three_null (Complex.isPrimitiveRoot_exp 3 (by decide)) arcLaw] with z hz
  have hr : 0 < ‖1-z.val^3‖ := norm_pos_iff.mpr hz
  rw [E,Insert.jac,Real.sq_sqrt (by positivity),show 2*t/2=t by ring,A]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (t * -Real.log (dist3 k root z)) = (dist3 k root z)^(-t) := by
    rw [Real.rpow_def_of_pos (pos _ _ _)]
    congr 1
    ring
  rw [he]
  apply Real.rpow_le_rpow_of_nonpos hr _ (neg_nonpos.mpr ht.le)
  change ‖1-z.val^3‖ ≤ max (delta k) ‖(1:ℂ)^3-z.val^3‖
  rw [one_pow]
  exact le_max_right _ _

theorem arc_cap {t : ℝ} (ht : 0 < t) (k : ℕ) (y : Boundary) :
    (∫⁻ z, E (t * A k y z) ∂arcLaw) ≤ cap t := by
  have hm : Measurable (fun z => E (t * A k y z)) :=
    E_cont.measurable.comp (measurable_const.mul (cont_slice k y).measurable)
  rw [← (arc_rotation y).lintegral_comp hm]
  have h (z : Boundary) : A k y (CircleSupport.rotate y z) = A k root z := by
    change -Real.log (max (delta k) ‖y.val^3-(y.val*z.val)^3‖) =
      -Real.log (max (delta k) ‖(1:ℂ)^3-z.val^3‖)
    rw [one_pow,mul_pow,show y.val^3-y.val^3*z.val^3 = y.val^3*(1-z.val^3) by ring,
      norm_mul,norm_pow,y.property,one_pow,one_mul]
  simp_rw [h]
  exact at_root ht k

end Star

end Barrier

end Chart
end DiskDet.Sobolev

