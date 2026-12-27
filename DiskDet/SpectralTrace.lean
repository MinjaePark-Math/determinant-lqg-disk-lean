import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.ConformalMass

/-! # Square summability for the conformal Dirichlet resolvent -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff Real
open InnerProductSpace

theorem mass_inner (x y : H0) : ⟪mass x,y⟫_ℝ = ⟪toL2 x,toL2 y⟫_ℝ := by
  rw [mass,ContinuousLinearMap.comp_apply,observe,ContinuousLinearMap.adjoint_inner_left]

theorem mass_intertwine (m : Multiplier) (x : H0) :
    mass (m.op x) = m.op.adjoint (mass x) := by
  have h : (fun y => mass (m.op y)) = fun y => m.op.adjoint (mass y) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    apply ext_inner_right ℝ
    intro y
    have he : (fun z => ⟪mass (m.op (into f)), z⟫_ℝ) =
        fun z => ⟪m.op.adjoint (mass (into f)),z⟫_ℝ := by
      apply dense_into.equalizer (by fun_prop) (by fun_prop)
      funext g
      simp only [Function.comp_apply,ContinuousLinearMap.adjoint_inner_left,mass_inner,
        Multiplier.op_into,toL2_into,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [values_ae (m.weight f),values_ae (m.weight g),values_ae f,values_ae g]
        with z hf hg hf' hg'
      rw [hf,hg,hf',hg']
      change g.val z * (m.w z * f.val z) = m.w z * g.val z * f.val z
      ring
    exact congrFun he y
  exact congrFun h x

variable {σ : ℂ → ℝ} (hσ : ContDiff ℝ ∞ σ)

def leftFactor : H0 →L[ℝ] H0 :=
  (2*π)⁻¹ • (multiplier hσ).op.adjoint.comp (multiplier hσ).op.adjoint

theorem factor_left (x : H0) :
    resolvent hσ x = leftFactor hσ (mass x) := by
  simp only [resolvent,leftFactor,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    mass_intertwine]

theorem square_trace {ι : Type} {u : ι → H0} (hu : Orthonormal ℝ u) :
    Summable (fun i => ‖resolvent hσ (u i)‖^2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((disk_trace u hu).mul_left (‖leftFactor hσ‖^2))
  intro i
  have he : ‖includeDual (u i)‖ = ‖mass (u i)‖ :=
    (InnerProductSpace.toDual ℝ H0).norm_map (mass (u i))
  rw [factor_left,he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((leftFactor hσ).le_opNorm _) 2

end DiskDet.Sobolev.Spectral

