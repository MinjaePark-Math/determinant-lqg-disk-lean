import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic

/-! Mean-square convergence and the exact squared cutoff error for an energy basis
embedded in a weaker Hilbert space. The deterministic images need not be orthogonal. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators

namespace DiskDet.Series
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hilbert-valued random variable ω ↦ z(ω) v. -/
def mode (z : Lp ℝ 2 μ) (v : E) : Lp E 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ v).compLp z

omit [CompleteSpace E] in
theorem mode_inner (z w : Lp ℝ 2 μ) (v u : E) :
    ⟪mode z v, mode w u⟫_ℝ = ⟪z,w⟫_ℝ * ⟪v,u⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ v).coeFn_compLp z,
    (ContinuousLinearMap.toSpanSingleton ℝ u).coeFn_compLp w] with ω hv hu
  change ⟪(ContinuousLinearMap.toSpanSingleton ℝ v).compLp z ω,
    (ContinuousLinearMap.toSpanSingleton ℝ u).compLp w ω⟫_ℝ = _
  rw [hv, hu]
  simp [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Sending a vector v to its multiple by a unit scalar mode is an isometry in L². -/
def modeIsometry (z : Lp ℝ 2 μ) (hz : ‖z‖ = 1) : E →ₗᵢ[ℝ] Lp E 2 μ where
  toFun := mode z
  map_add' := by
    intro u v
    unfold mode
    rw [← ContinuousLinearMap.add_compLp]
    congr 1
    ext
    simp [smul_add]
  map_smul' := by
    intro c v
    unfold mode
    rw [← ContinuousLinearMap.smul_compLp]
    congr 1
    ext
    simp [smul_comm]
  norm_map' := by
    intro v
    change ‖mode z v‖ = ‖v‖
    have h := mode_inner z z v v
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hz] at h
    nlinarith [norm_nonneg (mode z v), norm_nonneg v]

omit [CompleteSpace E] in
theorem mode_orthogonalFamily (z : ℕ → Lp ℝ 2 μ) (hz : Orthonormal ℝ z) :
    OrthogonalFamily ℝ (fun _ : ℕ => E) (fun j => modeIsometry (z j) (hz.1 j)) := by
  intro i j hij v u
  change ⟪mode (z i) v, mode (z j) u⟫_ℝ = 0
  rw [mode_inner, hz.2 hij, zero_mul]

/-- The weights are the images of the energy basis. Square summability is exactly
the Hilbert--Schmidt condition on the embedding into the observation space. -/
theorem mode_summable (z : ℕ → Lp ℝ 2 μ) (hz : Orthonormal ℝ z)
    (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    Summable (fun j => mode (z j) (v j)) :=
  ((mode_orthogonalFamily z hz).summable_iff_norm_sq_summable v).mpr hv

/-- Exact mean-square error in Section 5.2. The tail is indexed starting at n. -/
theorem cutoff_mean_square (z : ℕ → Lp ℝ 2 μ) (hz : Orthonormal ℝ z)
    (v : ℕ → E) (hv : Summable (fun j => ‖v j‖ ^ 2)) (a b : ℝ) (n : ℕ) :
    ‖(a - b) • (∑' j, mode (z (j+n)) (v (j+n)))‖ ^ 2 =
      (a-b)^2 * ∑' j, ‖v (j+n)‖^2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  have hz' : Orthonormal ℝ (fun j => z (j+n)) := hz.comp _ (add_left_injective n)
  have hser := mode_summable (fun j => z (j+n)) hz' (fun j => v (j+n))
    ((summable_nat_add_iff n).mpr hv)
  have hlim := hser.hasSum.tendsto_sum_nat.norm.pow 2
  have hs := ((summable_nat_add_iff n).mpr hv).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique _ hs
  convert hlim using 1
  ext k
  exact ((mode_orthogonalFamily (fun j => z (j+n)) hz').norm_sum (fun j => v (j+n)) (Finset.range k)).symm

end
end DiskDet.Series
