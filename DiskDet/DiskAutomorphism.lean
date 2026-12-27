import DiskDet.HarmonicTransport
import DiskDet.SobolevDisk
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The disk automorphisms in Proposition 2.3

The rotation and preimage of the origin are explicit. The Jacobian is
computed on the real tangent plane, with the area measure used by H₀¹.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

structure Chart where
  u : ℂ
  a : ℂ
  hu : ‖u‖ = 1
  ha : ‖a‖ < 1

namespace Chart
variable (c : Chart) {z : ℂ}

def act := automorphism c.u c.a

def inv : Chart where
  u := conj c.u
  a := -c.u * c.a
  hu := by rw [norm_conj, c.hu]
  ha := by rw [norm_mul, norm_neg, c.hu, one_mul]; exact c.ha

theorem rot : c.u * conj c.u = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, c.hu]

@[simp] theorem inv_inv : c.inv.inv = c := by
  have h : -conj c.u * (-c.u * c.a) = c.a := by
    rw [← mul_assoc, neg_mul_neg, mul_comm (conj c.u), c.rot, one_mul]
  cases c
  simp only [inv, starRingEnd_self_apply, h]

theorem interior (hz : z ∈ D) : c.act z ∈ D := by
  rw [mem_ball_zero_iff] at hz ⊢
  exact HarmonicMass.automorphism_interior c.hu c.ha hz

theorem denom (hz : ‖z‖ ≤ 1) : 1 - conj c.a * z ≠ 0 := by
  have h : ‖conj c.a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) c.ha hz
  exact sub_ne_zero.mpr fun he => by rw [← he,norm_one] at h; exact lt_irrefl _ h

theorem left (hz : z ∈ D) : c.inv.act (c.act z) = z := by
  have h := c.inv.denom (mem_ball_zero_iff.mp (c.interior hz)).le
  have d := c.denom (mem_ball_zero_iff.mp hz).le
  change conj c.u * ((c.act z - c.inv.a) / (1 - conj c.inv.a * c.act z)) = z
  rw [← mul_div_assoc,div_eq_iff h]
  simp only [act,automorphism,inv,map_mul,map_neg]
  let r := (z - c.a) / (1 - conj c.a * z)
  have e : r * (1 - conj c.a * z) = z - c.a := div_mul_cancel₀ _ d
  change conj c.u * (c.u * r - -c.u * c.a) =
    z * (1 - -conj c.u * conj c.a * (c.u * r))
  linear_combination z * c.rot + c.u * conj c.u * e

theorem right (hz : z ∈ D) : c.act (c.inv.act z) = z := by
  simpa only [inv_inv] using c.inv.left hz

theorem onto : c.act '' D = D := by
  exact Subset.antisymm (image_subset_iff.mpr (fun _ => c.interior))
    fun z hz => ⟨_,c.inv.interior hz,c.right hz⟩

theorem inj : InjOn c.act D := fun _ hx _ hy h =>
  (c.left hx).symm.trans ((congrArg c.inv.act h).trans (c.left hy))

theorem regular (hz : ‖z‖ ≤ 1) : ContDiffAt ℝ ∞ c.act z :=
  ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) <|
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (c.denom hz))

theorem hol (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ c.act z :=
  (differentiableAt_const c.u).mul ((differentiableAt_id.sub_const c.a).div
    ((differentiableAt_id.const_mul _).const_sub 1) (c.denom hz))

theorem derivative (hz : z ∈ D) (v : ℂ) :
    fderiv ℝ c.act z v = v * deriv c.act z := by
  rw [((c.hol (mem_ball_zero_iff.mp hz).le).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem jacobian (hz : z ∈ D) :
    (fderiv ℝ c.act z).det = ‖deriv c.act z‖ ^ 2 := by
  change LinearMap.det (fderiv ℝ c.act z).toLinearMap = _
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,c.derivative hz,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]

theorem area_change (g : ℂ → ℝ) :
    (∫ z in D, g z) = ∫ z in D, ‖deriv c.act z‖ ^ 2 * g (c.act z) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f' := fderiv ℝ c.act) volume
    measurableSet_ball (fun z hz => ((c.regular (mem_ball_zero_iff.mp hz).le).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) c.inj g
  rw [c.onto] at h
  refine h.trans (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)
  rw [c.jacobian hz,abs_of_nonneg (sq_nonneg _),smul_eq_mul]

end Chart
end DiskDet.Sobolev

