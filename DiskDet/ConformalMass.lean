import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.DiskMultiplier
import DiskDet.CompactEnergy

/-! # Compact Dirichlet mass operator for the conformal metric on the disk -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff Real
open InnerProductSpace

/-- Multiplication by the square root of the area density in the conformal chart. -/
def multiplier {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ) : Multiplier where
  w z := Real.exp (σ z)
  regular _ _ := hσ.contDiffAt.exp

variable {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ)

theorem cancel_multiplier (u : H0) :
    (multiplier hσ.neg).op ((multiplier hσ).op u) = u := by
  have he : (multiplier hσ.neg).op ∘ (multiplier hσ).op = id := by
    apply dense_into.equalizer (by fun_prop) continuous_id
    funext f
    simp only [Function.comp_apply,Multiplier.op_into,id_eq]
    apply congrArg into
    apply Subtype.ext
    funext z
    change Real.exp (-σ z) * (Real.exp (σ z) * f.val z) = f.val z
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  exact congrFun he u

def weighted (u : H0) := toL2 ((multiplier hσ).op u)

theorem weighted_inj : Function.Injective (weighted hσ) := by
  intro x y h
  have he := congrArg (multiplier hσ.neg).op (toL2_injective h)
  simpa only [cancel_multiplier] using he

/-- The normalized energy on H0 includes the factor (2π)⁻¹. Including
the same factor here gives the ordinary Dirichlet eigenvalue parameter. -/
def resolvent : H0 →L[ℝ] H0 :=
  (2 * π)⁻¹ • ((multiplier hσ).op.adjoint.comp (mass.comp (multiplier hσ).op))

theorem resolvent_compact : IsCompactOperator (resolvent hσ) := by
  exact ((mass_compact.comp_clm (multiplier hσ).op).clm_comp
    (multiplier hσ).op.adjoint).smul ((2*π)⁻¹)

theorem resolvent_form (u v : H0) :
    ⟪resolvent hσ u,v⟫_ℝ = (2*π)⁻¹ * ⟪weighted hσ u,weighted hσ v⟫_ℝ := by
  rw [resolvent,ContinuousLinearMap.smul_apply,real_inner_smul_left,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply,mass,ContinuousLinearMap.comp_apply,observe,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem symmetric : (resolvent hσ).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪resolvent hσ x,y⟫_ℝ = ⟪x,resolvent hσ y⟫_ℝ
  rw [real_inner_comm (resolvent hσ y) x,resolvent_form,resolvent_form,real_inner_comm (weighted hσ x) (weighted hσ y)]

theorem positive {u : H0} (hu : u ≠ 0) : 0 < ⟪resolvent hσ u,u⟫_ℝ := by
  have hn : weighted hσ u ≠ 0 := by
    intro hz
    exact hu (weighted_inj hσ (show weighted hσ u = weighted hσ 0 from
      hz.trans (by simp [weighted])))
  rw [resolvent_form,real_inner_self_eq_norm_sq]
  exact mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hn) _)

theorem test_form (f g : Test) :
    ⟪resolvent hσ (into f),into g⟫_ℝ =
      (2*π)⁻¹ * ∫ z in D, Real.exp (2*σ z)*f.val z*g.val z := by
  rw [resolvent_form,weighted,weighted,Multiplier.op_into,Multiplier.op_into,
    toL2_into,toL2_into,L2.inner_def,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    apply integral_congr_ae
    filter_upwards [values_ae ((multiplier hσ).weight f),values_ae ((multiplier hσ).weight g)]
      with z hx hy
    rw [hx,hy]
    change (Real.exp (σ z)*g.val z)*(Real.exp (σ z)*f.val z) = _
    rw [two_mul,Real.exp_add]
    ring
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (inside f ht)),mul_zero,zero_mul]

end DiskDet.Sobolev.Spectral

