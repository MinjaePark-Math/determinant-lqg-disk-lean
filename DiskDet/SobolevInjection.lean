import DiskDet.SobolevProbes

/-! # Injectivity of the Sobolev embedding
Integration against compactly supported Laplacians suffices to separate
all energy-completion elements, including those with no smooth representative.
-/
open MeasureTheory Topology
open scoped InnerProductSpace
namespace DiskDet.Sobolev
noncomputable section

theorem coefficient_energy (t : Test) (u : H0) :
    coefficient t (observe (toL2 u)) = ⟪u,into t⟫_ℝ := by
  have h : (fun v => coefficient t (observe (toL2 v))) = (fun v => ⟪v,into t⟫_ℝ) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext f
    simp only [Function.comp_apply,toL2_into,coefficient_bulk]
  exact congrFun h _

theorem toL2_injective : Function.Injective toL2 := by
  intro u v h
  have H : (fun g => ⟪u,g⟫_ℝ) = (fun g => ⟪v,g⟫_ℝ) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    simp only [Function.comp_apply,← coefficient_energy,h]
  exact ext_inner_right ℝ fun g => congrFun H g

theorem energy_observation_injective : Function.Injective (observe ∘ toL2) := by
  intro u v h
  have H : (fun g => ⟪u,g⟫_ℝ) = (fun g => ⟪v,g⟫_ℝ) := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    change observe (toL2 u) = observe (toL2 v) at h
    simp only [Function.comp_apply,← coefficient_energy,h]
  exact ext_inner_right ℝ fun g => congrFun H g

end
end DiskDet.Sobolev
