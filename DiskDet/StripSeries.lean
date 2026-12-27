import DiskDet.StripRadial

/-! Three quarters is large enough that the radial bound stays summable. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

namespace Radius

def cost (M : ℝ≥0∞) (n : ℕ) := (bound n) ^ (3/4:ℝ) * M

theorem cost_finite {M : ℝ≥0∞} (hM : M ≠ ∞) : (∑' k, cost M k) ≠ ∞ := by
  let f (k : ℕ) := (((k:ℝ)+1)^(9/8:ℝ))⁻¹
  have hs : Summable f := by
    have ht := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^(9/8:ℝ))⁻¹) 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num))
    simpa [f] using ht
  have he (k : ℕ) : ((decay k)^3)^(3/4:ℝ) = ENNReal.ofReal (f k) := by
    rw [← ENNReal.rpow_natCast_mul,decay,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.inv_rpow (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num [f]
  simp only [cost,bound,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),he]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
    (fun n => by unfold f; positivity) hs]
  have hb := budget_finite
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)) ENNReal.ofReal_ne_top) hM

theorem cost_tail {M : ℝ≥0∞} (hM : M ≠ ∞) :
    Tendsto (fun n => ∑' k, cost M (k+n)) atTop (𝓝 0) :=
  ENNReal.tendsto_sum_nat_add _ (cost_finite hM)

theorem fractional_sum (f : ℕ → ℝ≥0∞) :
    (∑' k, f k) ^ (3/4:ℝ) ≤ ∑' k, (f k) ^ (3/4:ℝ) := by
  have hi (s : Finset ℕ) : (∑ k ∈ s, f k) ^ (3/4:ℝ) ≤ ∑ k ∈ s, (f k) ^ (3/4:ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 3/4)]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
        (add_le_add le_rfl ih)
  exact le_of_tendsto_of_tendsto'
    ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.summable (f := f)).hasSum)
    ENNReal.summable.hasSum hi

theorem fractional_mean {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ^ (3/4:ℝ) ∂P) ≤ (∫⁻ x, f x ∂P) ^ (3/4:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (show Real.HolderConjugate (4/3) 4 by norm_num [Real.holderConjugate_iff])
    (f := fun x => f x ^ (3/4:ℝ)) (g := fun _ => 1)
    (hf.pow_const _).aemeasurable measurable_const.aemeasurable
  simpa only [Pi.mul_apply,mul_one,← ENNReal.rpow_mul,
    show (3/4:ℝ)*(4/3) = 1 by norm_num,ENNReal.rpow_one,ENNReal.one_rpow,
    lintegral_const,measure_univ,show (1:ℝ)/(4/3) = 3/4 by norm_num] using h

theorem series_bound {X : Type*} [MeasurableSpace X] (P : Measure X)
    {F : ℕ → X → ℝ≥0∞} {M : ℝ≥0∞} (hm : ∀ n, Measurable (F n))
    (he : ∀ n, (∫⁻ x, F n x ^ (3/4:ℝ) ∂P) ≤ cost M n) (N : ℕ) :
    (∫⁻ x, (∑' k, F (k+N) x) ^ (3/4:ℝ) ∂P) ≤ ∑' k, cost M (k+N) := by
  refine (lintegral_mono (fun x => fractional_sum (fun k => F (k+N) x))).trans ?_
  rw [lintegral_tsum (fun k => ((hm (k+N)).pow_const (3/4:ℝ)).aemeasurable)]
  exact ENNReal.tsum_le_tsum (fun k => he (k+N))

end Radius
end DiskDet.TripleAction.Strip
