import DiskDet.HarmonicRotations

/-! # Uniform comparison after deleting finitely many Gaussian modes -/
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

def coordSpace (j : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun x => x j) inferInstance

theorem coord_le (j : ℕ) : coordSpace j ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  measurable_iff_comap_le.mp (measurable_pi_apply j)

theorem coord_independent : iIndep coordSpace Pstd :=
  iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
    (fun _ => measurable_id)

def dropModes (n : ℕ) (x : ℕ → ℝ) (j : ℕ) := if n ≤ j then x j else 0

theorem measurable_dropModes (n : ℕ) :
    Measurable[⨆ j ≥ n, coordSpace j] (dropModes n) := by
  letI : MeasurableSpace (ℕ → ℝ) := ⨆ j ≥ n, coordSpace j
  refine measurable_pi_lambda _ ?_
  intro j
  by_cases h : n ≤ j
  · simp only [dropModes,if_pos h]
    exact Measurable.of_comap_le (le_iSup_of_le j (le_iSup_of_le h le_rfl))
  · simp only [dropModes,if_neg h]
    exact measurable_const

theorem drop_weight (n : ℕ) {x : ℕ → ℝ}
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    Summable (fun j => dropModes n x j ^ 2 * ‖planeMode j‖ ^ 2) := by
  apply (summable_nat_add_iff n).mp
  simpa only [dropModes,if_pos (Nat.le_add_left _ _)] using (summable_nat_add_iff n).mpr hx

theorem clean_of_weight {x : ℕ → ℝ}
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) : clean x = x := by
  apply if_pos
  rw [massSum,← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg
    (sq_nonneg _) (sq_nonneg _)) hx]
  exact ENNReal.ofReal_lt_top

theorem fourier_split (n : ℕ) {x : ℕ → ℝ}
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) (r : ℝ) (z : Boundary) :
    fourier r x z = (∑ j ∈ Finset.range n, x j * mode j (radialPoint r z)) +
      fourier r (dropModes n x) z := by
  have hy := drop_weight n hx
  have h := (field_locally hx).hasSum (radialPoint r z).property
  have g := (field_locally hy).hasSum (radialPoint r z).property
  rw [fourier, fourier, clean_of_weight hx, clean_of_weight hy, ← h.tsum_eq, ← g.tsum_eq,
    ← h.summable.sum_add_tsum_nat_add n, ← g.summable.sum_add_tsum_nat_add n]
  have hz : (∑ j ∈ Finset.range n, dropModes n x j * mode j (radialPoint r z)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [dropModes, if_neg (not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
  rw [hz,zero_add]
  simp only [dropModes, if_pos (Nat.le_add_left _ _)]

theorem compare_density (a : ℝ) (n : ℕ) {x : ℕ → ℝ}
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ r z,
      density a r x z ≤ b * density a r (dropModes n x) z ∧
      density a r (dropModes n x) z ≤ b * density a r x z := by
  let F := fun w : ℂ => a / 2 * ∑ j ∈ Finset.range n, x j * mode j w
  have hf : Continuous F :=
    continuous_const.mul (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_mode j))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨Real.exp C,(Real.exp_pos _).le,fun r z => ?_⟩
  have hh := hC (radialPoint r z) (ball_subset_closedBall (radialPoint r z).property)
  rw [Real.norm_eq_abs,abs_le] at hh
  unfold F at hh
  unfold density weight
  rw [fourier_split n hx r z, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

end Chart
end DiskDet.Sobolev

