import DiskDet.CircleAtomless

/-! # Summable cost for discarding arcs with excessive mass -/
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

def price (d : ℝ) (k : ℕ) := ENNReal.ofReal (Real.exp (d * scale k))

theorem price_pos (d : ℝ) (k : ℕ) : 0 < price d k :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem price_finite (d : ℝ) (k : ℕ) : price d k ≠ ⊤ := ENNReal.ofReal_ne_top

theorem choose {a d : ℝ} (ha' : a < 2) (hd : d < 1 - a^2/4) :
    ∃ b : ℝ, a < b ∧ d < 1 - rate a b := by
  have h : 0 < 1 - a^2/4 - d := by linarith
  refine ⟨a + (1 - a^2/4 - d),by linarith,?_⟩
  unfold rate
  nlinarith [mul_pos (sub_pos.mpr ha') h]

def budget (a b d : ℝ) (l : ℕ) := ∑' j, price d (j+l) * pairTail a b (j+l)

theorem budget_zero {a b d : ℝ} (hd : 0 < d) (h : d < 1 - rate a b) :
    Tendsto (budget a b d) atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add (fun k => price d k * pairTail a b k)
  let C := a^2/4 * (2+2*Real.log 2+4*Real.log 3) + Real.log 2
  let B (k : ℕ) := ENNReal.ofReal (Real.exp (C - (1-rate a b-d) * scale k))
  let F (j : ℕ) := ENNReal.ofReal (Real.exp ((1-rate a b) - (1-rate a b) * scale j))
  have he (k j : ℕ) : price d k * pairTerm a b (j+k) = B k * F j := by
    unfold price pairTerm pairBound delta B F C scale
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_log (show (0:ℝ)<2 by norm_num)]
    simp only [Real.log_exp, Nat.cast_add, ← Real.exp_add]
    congr 2
    ring
  have eq (k : ℕ) : price d k * pairTail a b k = B k * ∑' j, F j := by
    unfold pairTail
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
    exact tsum_congr (he k)
  simp_rw [eq]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (series (by linarith : 0 < 1-rate a b-d) C)
    (series (by linarith : 0 < 1-rate a b) _)

def charge (a b d : ℝ) (k n : ℕ) (x : ℕ → ℝ) :=
  if k ≤ n then price d k * closeMass a b k n x else 0

theorem charge_meas (a b d : ℝ) (k n : ℕ) : Measurable (charge a b d k n) := by
  unfold charge
  split_ifs with h
  · exact measurable_const.mul (close_meas a b k n)
  · exact measurable_const

theorem charge_mean {a : ℝ} (ha : 0 < a) (b d : ℝ) (k n : ℕ) :
    (∫⁻ x, charge a b d k n x ∂Pstd) ≤ price d k * pairTail a b k := by
  unfold charge
  by_cases h : k ≤ n
  · simp only [if_pos h]
    rw [lintegral_const_mul _ (close_meas a b k n)]
    exact mul_le_mul_left' (close_mean ha b h) _
  · simp [h]

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

