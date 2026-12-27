import DiskDet.ChartDual
import DiskDet.CenteredChar
import DiskDet.BasisEnergy

/-! # Invariance of the zero-boundary Gaussian law under distributional pullback -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart

def embedding : H0 →L[ℝ] H0 := observe.comp toL2

theorem bulk_variance (B : SmoothBasis) (t : H0) :
    (∑' i, ⟪bulk B.e i,t⟫_ℝ ^ 2) = ‖embedding.adjoint t‖ ^ 2 := by
  let b := HilbertBasis.mk B.ortho B.total.ge
  have he (i : ℕ) : embedding (b i) = bulk B.e i := by
    simp only [b,HilbertBasis.coe_mk,Function.comp_apply,embedding,
      ContinuousLinearMap.comp_apply,toL2_into,bulk]
  have hv : HasSum (fun i => ⟪bulk B.e i,t⟫_ℝ ^ 2) (‖embedding.adjoint t‖ ^ 2) := by
    convert BasisEnergy.covariance_hasSum embedding b t t using 1
    · funext i
      rw [sq,he, real_inner_comm t (bulk B.e i)]
    · exact (real_inner_self_eq_norm_sq _).symm
  exact hv.tsum_eq

theorem bulk_char (B : SmoothBasis) (t : H0) :
    charFun (gaussianLaw B.e).toMeasure t =
      Complex.exp (-(‖embedding.adjoint t‖ ^ 2 : ℝ) / (2 : ℂ)) := by
  rw [gaussianLaw,Neumann.block_char _ (bulk_summable B.e B.ortho),bulk_variance]

variable (c : Chart)

theorem dual_variance (t : H0) :
    ‖embedding.adjoint (c.dual.adjoint t)‖ = ‖embedding.adjoint t‖ := by
  have he : embedding.adjoint (c.dual.adjoint t) = c.inv.action (embedding.adjoint t) := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    change ⟪t,c.dual (observe (toL2 u))⟫_ℝ = _
    rw [intertwine]
    have hi : ⟪c.action (c.inv.action (embedding.adjoint t)),c.action u⟫_ℝ =
        ⟪c.inv.action (embedding.adjoint t),u⟫_ℝ := c.unitary.inner_map_map _ _
    rw [c.action_inverse,ContinuousLinearMap.adjoint_inner_left] at hi
    exact hi
  rw [he,action_norm]

/-- The actual distribution-valued law is invariant for every smooth
Dirichlet basis. No conformal invariance assumption is used. -/
theorem bulk_invariant (B : SmoothBasis) :
    MeasurePreserving c.dual (gaussianLaw B.e).toMeasure (gaussianLaw B.e).toMeasure := by
  refine ⟨c.dual.continuous.measurable,?_⟩
  apply Measure.ext_of_charFun
  funext t
  have h : charFun ((gaussianLaw B.e).toMeasure.map c.dual) t =
      charFun (gaussianLaw B.e).toMeasure (c.dual.adjoint t) := by
    rw [charFun_apply,charFun_apply,integral_map c.dual.continuous.aemeasurable
      (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [h,bulk_char,bulk_char,c.dual_variance]

end Chart
end DiskDet.Sobolev

