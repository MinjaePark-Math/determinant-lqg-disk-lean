import DiskDet.SobolevProbes

/-! The inhomogeneous Sobolev norm of a smooth disk test is bounded by
its normalized Dirichlet norm. -/

open MeasureTheory Complex Metric
open scoped InnerProductSpace
namespace DiskDet.Sobolev

noncomputable section

private theorem product_integrable (u : Test) :
    IntegrableOn (fun z => u.val z * u.val z) D :=
  ((smooth u).continuous.mul (smooth u).continuous).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1) |>.mono_set ball_subset_closedBall

/-- The two coordinate derivatives recover the Dirichlet norm, with the
factor `2π` dictated by the normalization of the energy inner product. -/
theorem dir_norm_sq (u : Test) :
    ‖values (dir 1 u)‖^2 + ‖values (dir I u)‖^2 = 2 * Real.pi * ‖into u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, energy, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_mul,
    ← plane_values, ← plane_values, HarmonicMass.plane_inner, HarmonicMass.plane_inner,
    ← integral_add (product_integrable (dir 1 u)) (product_integrable (dir I u))]
  rfl

/-- Uniform Sobolev estimate on the entire dense space of smooth tests. -/
theorem sobolev_bound : ∃ C : ℝ, 0 < C ∧ ∀ u : Test,
    ‖values u‖^2 + ‖values (dir 1 u)‖^2 + ‖values (dir I u)‖^2 ≤ C * ‖into u‖^2 := by
  refine ⟨‖toL2‖^2 + 2 * Real.pi, by positivity, fun u => ?_⟩
  rw [add_assoc, dir_norm_sq, add_mul, ← mul_pow, ← toL2_into]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (toL2.le_opNorm (into u)) 2) _

end
end DiskDet.Sobolev
