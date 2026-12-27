import DiskDet.RadialKernelVector
import DiskDet.SequenceSeparation

/-! # The energy distance between two Fourier prefixes -/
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

namespace Barrier

namespace LowerTail

open Frostman

open Neumann DiskDet.GaussianDistance DiskDet.SequenceLaw
variable {m : ℕ}

def move (x y : Fin m → ℝ) := ∑ i : Fin m, (y i - x i) • modeEmb i

theorem norm_move (x y : Fin m → ℝ) : ‖move x y‖ = dist (pack y) (pack x) := by
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have ho := modeEmb_ortho.comp (Fin.val : Fin m → ℕ) Fin.val_injective
  exact ho.orthogonalFamily.norm_sum (fun i => y i - x i) Finset.univ

theorem coeff (j : ℕ) (w : D) : ⟪modeEmb j,Neumann.kernel w⟫_ℝ = mode j w := by
  have h := (kernel_sum w).mapL (innerSL ℝ (modeEmb j))
  change HasSum (fun i => ⟪modeEmb j,mode i w • modeEmb i⟫_ℝ) ⟪modeEmb j,Neumann.kernel w⟫_ℝ at h
  rw [← h.tsum_eq,tsum_eq_single j]
  · rw [real_inner_smul_right,orthonormal_iff_ite.mp modeEmb_ortho,if_pos rfl,mul_one]
  · intro i hi
    rw [real_inner_smul_right,orthonormal_iff_ite.mp modeEmb_ortho,
      if_neg (Ne.symm hi),mul_zero]

theorem tail_eq (x y : Fin m → ℝ) (u : ℕ → ℝ) :
    dropModes m (joinBlocks (x,u)) = dropModes m (joinBlocks (y,u)) := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumNatEquiv m).surjective i
  cases j with
  | inl j =>
    change (if m ≤ j.val then _ else (0:ℝ)) = (if m ≤ j.val then _ else (0:ℝ))
    rw [if_neg (not_le.mpr j.isLt),if_neg (not_le.mpr j.isLt)]
  | inr j => simp only [dropModes,joinBlocks,Equiv.symm_apply_apply,Sum.elim_inr]

def regular : Set (ℕ → ℝ) :=
  (toMeasurable Pstd {x | ¬ Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)})ᶜ

theorem regular_meas : MeasurableSet regular := (measurableSet_toMeasurable _ _).compl

theorem regular_ae : ∀ᵐ x ∂Pstd, x ∈ regular :=
  ae_iff.mpr (by
    simp only [regular,mem_compl_iff,not_not,setOf_mem_eq,measure_toMeasurable]
    exact ae_iff.mp weighted_ae)

theorem regular_spec {x} (h : x ∈ regular) :
    Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2) :=
  Classical.byContradiction fun hn => h (subset_toMeasurable _ _ hn)

theorem X_change (n : ℕ) (x y : Fin m → ℝ) (u : ℕ → ℝ) (z : Boundary)
    (hx : joinBlocks (x,u) ∈ regular) (hy : joinBlocks (y,u) ∈ regular) :
    X n (joinBlocks (y,u)) z = X n (joinBlocks (x,u)) z + ⟪move x y,vec n z⟫_ℝ := by
  rw [X,fourier_split m (regular_spec hy),fourier_split m (regular_spec hx),tail_eq x y,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,move,sum_inner,add_right_comm]
  simp_rw [real_inner_smul_left,vec,coeff,join_fin,sub_mul]
  unfold V
  rw [Finset.sum_sub_distrib,add_sub_cancel]

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


