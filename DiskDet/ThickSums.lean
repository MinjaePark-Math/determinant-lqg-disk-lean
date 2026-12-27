import DiskDet.ThickGrid
import DiskDet.ThickGaussian

/-! # Summability of the discarded mass and the retained Hausdorff costs -/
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

theorem finite_series {f : ∀ k, Fin (count k) → (ℕ → ℝ) → ℝ≥0∞}
    (hm : ∀ k i, Measurable (f k i)) {B : ℕ → ℝ≥0∞}
    (he : ∀ k i, (∫⁻ x, f k i x ∂Pstd) ≤ B k)
    (hb : (∑' k, (count k : ℝ≥0∞) * B k) ≠ ⊤) :
    ∀ᵐ x ∂Pstd, (∑' k, ∑ i, f k i x) ≠ ⊤ := by
  have m (k : ℕ) : Measurable (fun x => ∑' i, f k i x) :=
    Measurable.ennreal_tsum (hm k)
  have h (k : ℕ) : (∫⁻ x, ∑' i, f k i x ∂Pstd) ≤ (count k : ℝ≥0∞) * B k := by
    rw [lintegral_tsum (fun i => (hm k i).aemeasurable)]
    apply (ENNReal.tsum_le_tsum (he k)).trans
    simp [tsum_fintype]
  have hf : (∫⁻ x, ∑' k, ∑' i, f k i x ∂Pstd) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (m k).aemeasurable)]
    exact ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum h)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum m) hf] with x hx
  simpa only [tsum_fintype] using hx.ne

theorem sum_bound {B : ℕ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (C : ℝ)
    (he : ∀ k, ENNReal.ofReal (Real.exp (scale k)) * B k =
      ENNReal.ofReal (Real.exp (C - t * scale k))) :
    (∑' k, (count k : ℝ≥0∞) * B k) ≠ ⊤ := by
  have hb : (∑' k, ENNReal.ofReal netConst * ENNReal.ofReal (Real.exp (C-t*scale k))) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (series ht C)
  apply ne_top_of_le_ne_top hb
  apply ENNReal.tsum_le_tsum
  intro k
  apply (mul_le_mul_right' (size k) (B k)).trans
  rw [mul_assoc,he]

theorem miss_sum {a b : ℝ} (hab : b < a) :
    (∑' k, (count k : ℝ≥0∞) * (miss a b k * ENNReal.ofReal (delta k))) ≠ ⊤ := by
  apply sum_bound (t := ((a-b)/2)^2) (by have := sub_pos.mpr hab; positivity)
    (a*((a-b)/2)*Real.log 3)
  intro k
  unfold miss delta
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem hit_sum {b d : ℝ} (hd : 0 < d) (hb : 1-b^2/4 < d) :
    (∑' k, (count k : ℝ≥0∞) * (ENNReal.ofReal (delta k) ^ d * hit b k)) ≠ ⊤ := by
  apply sum_bound (t := d+b^2/4-1) (by linarith) 0
  intro k
  unfold hit
  rw [ENNReal.ofReal_rpow_of_nonneg (delta_pos k).le hd.le,delta,← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  ring

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

