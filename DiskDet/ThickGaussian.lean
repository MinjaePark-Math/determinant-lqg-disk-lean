import DiskDet.CircleAtomless

/-! # Uniform Gaussian bounds at deterministic centers of boundary arcs -/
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

namespace Thick

def high (b : ℝ) (k : ℕ) (y : Boundary) :=
  {x : ℕ → ℝ | b * scale k ≤ X k x y}

theorem high_meas (b : ℝ) (k : ℕ) (y : Boundary) : MeasurableSet (high b k y) :=
  measurableSet_le measurable_const (slice (Xmeas k) y)

def hit (b : ℝ) (k : ℕ) := ENNReal.ofReal (Real.exp (-(b^2/4) * scale k))
def miss (a b : ℝ) (k : ℕ) :=
  ENNReal.ofReal (Real.exp (a*((a-b)/2)*Real.log 3 - ((a-b)/2)^2 * scale k))

theorem high_bound {b : ℝ} (hb : 0 < b) (k : ℕ) (y : Boundary) :
    (Pstd) (high b k y) ≤ hit b k := by
  have h := exp_three k k k y y y (b/2) 0 0 (-(b/2)*b*scale k)
  have he : (∫⁻ x, ENNReal.ofReal (Real.exp (b/2 * X k x y + 0 * X k x y +
      0 * X k x y + -(b/2)*b*scale k)) ∂Pstd) = hit b k := by
    rw [h,hit]
    congr 2
    ring
  rw [← he]
  have hle (x) : (high b k y).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ENNReal.ofReal (Real.exp (b/2 * X k x y + 0 * X k x y +
        0 * X k x y + -(b/2)*b*scale k)) := by
    by_cases hx : x ∈ high b k y
    · rw [indicator_of_mem hx,← ENNReal.ofReal_one,← Real.exp_zero]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      change b * scale k ≤ X k x y at hx
      nlinarith
    · simp [hx]
  have ht := lintegral_mono (μ := Pstd) hle
  rwa [lintegral_indicator (high_meas b k y),setLIntegral_const,one_mul] at ht

theorem miss_bound {a b : ℝ} (ha : 0 < a) (hab : b < a) {k n : ℕ} (hn : k ≤ n)
    {z y : Boundary} (hz : ‖z.val-y.val‖ ≤ delta k) :
    (∫⁻ x, (high b k y)ᶜ.indicator (fun x => ENNReal.ofReal (W a n x z)) x ∂Pstd) ≤
      miss a b k := by
  let t := (a-b)/2
  have ht : 0 < t := by unfold t; linarith
  apply le_trans _ (exp_three n k k z y y (a/2) (-t) 0
    (-a^2 * scale n/4 + t*b*scale k) |>.le.trans ?_)
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ (high b k y)ᶜ
    · rw [indicator_of_mem hx,Weq]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_exp]
      have h : X k x y ≤ b * scale k := le_of_not_ge hx
      linarith only [mul_le_mul_of_nonneg_left h ht.le]
    · simp [hx]
  · unfold miss
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (k_lower hn hz) (show 0 ≤ a/2*t by positivity)
    unfold t at *
    linarith only [he]

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

