import DiskDet.ChartTests

/-! # Conformal isometry of the disk Dirichlet space -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart

def testEquiv : Test ≃ₗ[ℝ] G₀ :=
  LinearEquiv.ofInjective normalized (by
    intro f g h
    exact into_injective (congrArg inc (Subtype.ext h)))

theorem norm_testEquiv (f : Test) : ‖testEquiv f‖ = ‖into f‖ := rfl

theorem extend_test (T : Test →ₗ[ℝ] Test) {C : ℝ}
    (hb : ∀ f, ‖into (T f)‖ ≤ C * ‖into f‖) :
    ∃ A : H0 →L[ℝ] H0, ∀ f, A (into f) = into (T f) := by
  let R := (into.comp (T.comp testEquiv.symm.toLinearMap)).mkContinuous C
    (fun x => by
      change ‖into (T (testEquiv.symm x))‖ ≤ _
      have h := hb (testEquiv.symm x)
      rwa [← norm_testEquiv (testEquiv.symm x),testEquiv.apply_symm_apply] at h)
  refine ⟨R.extend inc dense_inc iso_inc.isUniformInducing,fun f => ?_⟩
  change R.extend inc dense_inc iso_inc.isUniformInducing (inc (testEquiv f)) = _
  rw [ContinuousLinearMap.extend_eq]
  change into (T (testEquiv.symm (testEquiv f))) = _
  rw [testEquiv.symm_apply_apply]

variable (c : Chart)

theorem norm_pull (f : Test) : ‖into (c.pull f)‖ = ‖into f‖ := by
  have h := c.isometric f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def action : H0 →L[ℝ] H0 :=
  (extend_test c.pull (C := 1) (fun f => by rw [one_mul,c.norm_pull])).choose

theorem action_into (f : Test) : c.action (into f) = into (c.pull f) :=
  (extend_test c.pull (C := 1) (fun f => by rw [one_mul,c.norm_pull])).choose_spec f

theorem action_inverse (u : H0) : c.action (c.inv.action u) = u := by
  have h : (fun v => c.action (c.inv.action v)) = id := by
    apply dense_into.equalizer (by fun_prop) continuous_id
    funext t
    simp only [Function.comp_apply,action_into,c.cancel,id_eq]
  exact congrFun h u

theorem action_norm (u : H0) : ‖c.action u‖ = ‖u‖ := by
  have h : (fun v => ‖c.action v‖) = (fun v : H0 => ‖v‖) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    simp only [Function.comp_apply,c.action_into,c.norm_pull]
  exact congrFun h u

def unitary : H0 ≃ₗᵢ[ℝ] H0 :=
  LinearIsometryEquiv.ofSurjective
    (⟨c.action.toLinearMap,c.action_norm⟩ : H0 →ₗᵢ[ℝ] H0)
    fun y => ⟨c.inv.action y,c.action_inverse y⟩

theorem unitary_into (f : Test) : c.unitary (into f) = into (c.pull f) := c.action_into f

end Chart
end DiskDet.Sobolev

