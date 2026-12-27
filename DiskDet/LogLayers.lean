import DiskDet.RadialKernelVector

/-! # Bounding the logarithmic potential by summing ball masses -/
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

def height (k : ℕ) := 2 * scale k + 2 + 2 * Real.log 2

def cap (n k : ℕ) (z y : Boundary) := min (K (V n y) (V n z)) (height k)

theorem cap_int (n k : ℕ) (z : Boundary) (μ : Measure Boundary) [IsFiniteMeasure μ] :
    Integrable (cap n k z) μ :=
  ((kernel_cont n z).min continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem layer (n k : ℕ) (z y : Boundary) :
    cap n (k+1) z y ≤ cap n k z y + 2 * (ball z (delta k / 2)).indicator (1 : Boundary → ℝ) y := by
  have he : height (k+1) = height k + 2 := by
    unfold height scale
    push_cast
    ring
  by_cases h : y ∈ ball z (delta k / 2)
  · rw [indicator_of_mem h,Pi.one_apply,mul_one,cap,cap,he]
    rw [← min_add_add_right]
    exact min_le_min (by linarith) le_rfl
  rw [indicator_of_notMem h,mul_zero,add_zero,cap,cap]
  apply le_min (min_le_left _ _)
  apply (min_le_left _ _).trans
  apply k_shell
  left
  rw [mem_ball,Subtype.dist_eq,dist_eq_norm,not_lt] at h
  apply le_trans _ h
  have hd : delta (k+1) * Real.exp 1 = delta k := by
    unfold delta scale
    rw [← Real.exp_add]
    push_cast
    congr 1
    ring
  nlinarith [delta_pos (k+1),Real.add_one_le_exp 1]

def reserve (d : ℝ) (k : ℕ) := 2 * Real.exp (-(d * scale k)) / (1 - Real.exp (-d))

theorem reserve_pos {d : ℝ} (hd : 0 < d) (k : ℕ) : 0 < reserve d k :=
  div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem reserve_step {d : ℝ} (hd : 0 < d) (k : ℕ) :
    2 * Real.exp (-(d * scale k)) + reserve d (k+1) = reserve d k := by
  have he : -(d * scale (k+1)) = -(d * scale k) + -d := by
    unfold scale
    push_cast
    ring
  have hn := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).ne'
  unfold reserve
  rw [he,Real.exp_add]
  field_simp
  ring

theorem local_bound (a b d : ℝ) {l k n : ℕ} (hl : l ≤ k) (hk : k ≤ n)
    (x : ℕ → ℝ) (z : Boundary) :
    (trim a b d l n x : Measure Boundary).real (ball z (delta k / 2)) ≤
      Real.exp (-(d * scale k)) := by
  have hi : (price d k)⁻¹ = ENNReal.ofReal (Real.exp (-(d * scale k))) := by
    rw [Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _),price]
  have h := trim_ball a b d hl hk x z
  rw [hi] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


