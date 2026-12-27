import DiskDet.NeumannSpace

/-! # Orthogonality of the two gradient families on the disk

The normalized harmonic gradients are orthonormal and annihilate the
entire zero-boundary energy completion. -/

open MeasureTheory Complex Set InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace DiskDet.Sobolev.Neumann

noncomputable section

/-- The normalized real inner product on gradients restricted to the disk
agrees with the Dirichlet integral for arbitrary smooth functions. -/
theorem diskGrad_energy {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ⟪factor • diskGrad f hf, factor • diskGrad g hg⟫_ℝ = (2 * Real.pi)⁻¹ *
      ∫ z in D, fderiv ℝ f z 1 * fderiv ℝ g z 1 +
        fderiv ℝ f z I * fderiv ℝ g z I := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, factor, inv_pow,
    Real.sq_sqrt (by positivity), L2.inner_def, ← integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  filter_upwards [diskGrad_ae hf, diskGrad_ae hg] with z hz hw
  rw [hz, hw]
  by_cases h : z ∈ D
  · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
    have hi (p : ℂ → ℝ) (v : ℂ) : fderiv ℝ p z v = ⟪gradient p z,v⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply).symm
    rw [hi f 1, hi g 1, hi f I, hi g I]
    simp [Complex.mul_re, mul_comm]
  · simp [h]

/-- The normalized gradients of the cosine and sine modes are orthonormal. -/
theorem mode_ortho : Orthonormal ℝ (fun j : ℕ => factor • modeGrad j) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold modeGrad
  rw [diskGrad_energy]
  exact HarmonicEnergy.mode_energy i j

/-- Orthogonality to zero-boundary gradients passes from compactly supported
smooth tests to their completion by continuity. -/
theorem mode_bulk (j : ℕ) (u : H0) : ⟪(u.val : Grad), factor • modeGrad j⟫_ℝ = 0 := by
  let A : Grad →L[ℝ] ℝ := innerSL ℝ (factor • modeGrad j)
  have h : G₀.topologicalClosure ≤ LinearMap.ker A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (show IsClosed {u : Grad | A u = 0} from
      isClosed_eq A.continuous continuous_const)
    rintro _ ⟨t, rfl⟩
    change ⟪factor • modeGrad j, factor • gradients t⟫_ℝ = 0
    rw [modeGrad, ← diskGrad_test, diskGrad_energy, DirichletEnergy.disk_harmonic_test_energy
      (HarmonicMass.harmonic j D) ((smooth t).of_le (by simp)) (inside t), mul_zero]
  rw [real_inner_comm]
  exact h u.property

end
end DiskDet.Sobolev.Neumann

