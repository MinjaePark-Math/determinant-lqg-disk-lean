import DiskDet.FrostmanPrice
import DiskDet.FrostmanCompact
import DiskDet.PerimeterDimension

/-! # Converting discrete ball bounds to a Hausdorff measure comparison -/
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

namespace Frostman

theorem scale_choice {r : ℝ} (hr : 0 < r) {l : ℕ} (hl : r ≤ delta l / 4) :
    ∃ k ≥ l, r < delta k / 2 ∧ delta k ≤ (4 * Real.exp 1) * r := by
  have h := shrink.eventually (gt_mem_nhds (show 0 < 4*r by positivity))
  obtain ⟨n,hn,hrn⟩ := ((eventually_ge_atTop l).and h).exists
  let P (i : ℕ) := 4*r ≤ delta i
  let k := Nat.findGreatest P n
  have hk : k ≤ n := Nat.findGreatest_le _
  have h₁ : l ≤ k := Nat.le_findGreatest hn (show P l by unfold P; linarith)
  have h₂ : 4*r ≤ delta k := Nat.findGreatest_spec (P := P) hn (by unfold P; linarith)
  have h₃ : k < n := lt_of_le_of_ne hk (fun e => by rw [e] at h₂; exact hrn.not_ge h₂)
  have h₄ : delta (k+1) ≤ 4*r := le_of_not_ge
    (Nat.findGreatest_is_greatest (P := P) (show k < k+1 by omega) h₃)
  have he : delta k = Real.exp 1 * delta (k+1) := by
    rw [delta,delta,← Real.exp_add,scale,scale,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  refine ⟨k,h₁,by linarith,?_⟩
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h₄ (Real.exp_pos 1).le]

theorem price_value {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    (price d k)⁻¹ = ENNReal.ofReal (delta k) ^ d := by
  rw [price,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg,
    ENNReal.ofReal_rpow_of_nonneg (delta_pos _).le hd,delta,← Real.exp_mul]
  congr 2
  ring

def factor (d : ℝ) := ENNReal.ofReal (4 * Real.exp 1) ^ d

theorem diameter_bound {d : ℝ} (hd : 0 ≤ d) {l : ℕ} {μ ν : Measure Boundary}
    [NoAtoms μ] (hv : ν ≤ μ)
    (hb : ∀ k ≥ l, ∀ z : Boundary, ν (ball z (delta k / 2)) ≤ (price d k)⁻¹)
    (S : Set Boundary) (hS : EMetric.diam S ≤ ENNReal.ofReal (delta l/4)) :
    ν S ≤ factor d * EMetric.diam S ^ d := by
  rcases S.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  let D := EMetric.diam S
  have hD : D ≠ ⊤ := ne_of_lt (hS.trans_lt ENNReal.ofReal_lt_top)
  by_cases h : D = 0
  · have he : S ⊆ {z} := fun y hy => (EMetric.diam_eq_zero_iff.mp h) hy hz
    apply ((measure_mono he).trans (Measure.le_iff'.mp hv {z})).trans
    rw [measure_singleton]
    exact zero_le _
  have hr := ENNReal.toReal_pos h hD
  have hl : D.toReal ≤ delta l / 4 := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rwa [ENNReal.toReal_ofReal (by have := delta_pos l; positivity)] at h'
  obtain ⟨k,hk,hu,hv'⟩ := scale_choice hr hl
  have hs : S ⊆ ball z (delta k / 2) := by
    intro y hy
    have he : ENNReal.ofReal (dist y z) ≤ D := by
      rw [← edist_dist]
      exact EMetric.edist_le_diam_of_mem hy hz
    exact ((ENNReal.ofReal_le_iff_le_toReal hD).mp he).trans_lt hu
  apply ((measure_mono hs).trans (hb k hk z)).trans
  rw [price_value hd,factor,← ENNReal.mul_rpow_of_nonneg _ _ hd]
  apply ENNReal.rpow_le_rpow _ hd
  have he := ENNReal.ofReal_le_ofReal hv'
  rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hD] at he

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

