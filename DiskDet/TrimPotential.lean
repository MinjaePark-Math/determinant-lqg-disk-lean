import DiskDet.LogLayers

/-! # The trimmed measures have uniformly bounded normalized energy -/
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

theorem potential (a b : ℝ) {d : ℝ} (hd : 0 < d) {l n : ℕ} (hl : l ≤ n)
    (x : ℕ → ℝ) (z : Boundary) :
    let μ := (trim a b d l n x : Measure Boundary)
    (∫ y, K (V n y) (V n z) ∂μ) ≤ μ.real univ * height l + reserve d l := by
  let μ := (trim a b d l n x : Measure Boundary)
  let F (k : ℕ) := ∫ y, cap n k z y ∂μ
  have step (k : ℕ) (hk : l ≤ k) (hn : k < n) :
      F (k+1) + reserve d (k+1) ≤ F k + reserve d k := by
    have hi : Integrable ((ball z (delta k/2)).indicator (1 : Boundary → ℝ)) μ :=
      (integrable_const (1:ℝ)).indicator measurableSet_ball
    have h := integral_mono (cap_int n (k+1) z μ)
      ((cap_int n k z μ).add (hi.const_mul 2)) (layer n k z)
    simp only [Pi.add_apply,integral_add (cap_int n k z μ) (hi.const_mul 2),
      integral_const_mul,integral_indicator_one measurableSet_ball] at h
    have hh : μ.real (ball z (delta k/2)) ≤ Real.exp (-(d * scale k)) :=
      local_bound a b d hk hn.le x z
    unfold F
    linarith [reserve_step hd k]
  have mono (k : ℕ) (hk : l ≤ k) (hn : k ≤ n) :
      F k + reserve d k ≤ F l + reserve d l := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (step k hk hn).trans (ih (by omega))
  have hf : F n = ∫ y, K (V n y) (V n z) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun _ => min_eq_left (k_shell (Or.inr rfl))
  have hlo : F l ≤ μ.real univ * height l := by
    have h := integral_mono (cap_int n l z μ) (integrable_const (height l))
      (fun _ => min_le_right _ _)
    rwa [integral_const,smul_eq_mul] at h
  change (∫ y, K (V n y) (V n z) ∂μ) ≤ μ.real univ * height l + reserve d l
  rw [← hf]
  linarith [mono n hl le_rfl,reserve_pos hd n]

def energyRate (d t : ℝ) (l : ℕ) := Real.sqrt (height l + reserve d l / t)

theorem center_bound (a b : ℝ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    {l n : ℕ} (hl : l ≤ n) (x : ℕ → ℝ)
    (hm : t ≤ (trim a b d l n x : Measure Boundary).real univ) :
    let μ := (trim a b d l n x : Measure Boundary)
    ‖center n μ‖ ≤ energyRate d t l * μ.real univ := by
  let μ := (trim a b d l n x : Measure Boundary)
  let m := μ.real univ
  have hpos : 0 < m := ht.trans_le hm
  have hb : ∀ z, ⟪center n μ,vec n z⟫_ℝ ≤ m * height l + reserve d l := by
    intro z
    rw [center_kernel]
    exact potential a b hd hl x z
  have hi : Integrable (fun z => ⟪center n μ,vec n z⟫_ℝ) μ :=
    ((innerSL ℝ (center n μ)).continuous.comp (vec_cont n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi (integrable_const (m * height l + reserve d l)) hb
  rw [← center_inner,real_inner_self_eq_norm_sq,integral_const,smul_eq_mul] at h
  change ‖center n μ‖ ^ 2 ≤ m * (m * height l + reserve d l) at h
  change ‖center n μ‖ ≤ energyRate d t l * m
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hpos.le)
  apply h.trans
  rw [mul_pow]
  have hp : 0 ≤ height l + reserve d l / t := by
    have hsl := scale_pos l
    have hln := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have := reserve_pos hd l
    unfold height
    positivity
  rw [Real.sq_sqrt hp]
  have he : reserve d l ≤ reserve d l / t * m := by
    calc
      _ = reserve d l / t * t := (div_mul_cancel₀ _ ht.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg (reserve_pos hd l).le ht.le)
  nlinarith [mul_le_mul_of_nonneg_left he hpos.le]

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


