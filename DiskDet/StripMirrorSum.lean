import DiskDet.StripMirrorCut

/-! Tests of the location of the first grid crossing and of the endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Mirror
variable {F : ℝ → ℝ≥0∞} {s : ℝ}

variable {J : ℝ → ℝ → ℝ≥0∞}

def sample (x t : ℝ) (n : ℕ) (J : ℝ → ℝ → ℝ≥0∞) (f : Motion) :=
  ∑' k, if time n k ≤ t then
    (first 0 x n k).indicator (fun g => J (g (time n k)) (g t)) f else 0

theorem sample_meas (x t : ℝ) (n : ℕ) (hj : Measurable (Function.uncurry J)) :
    Measurable (sample x t n J) := by
  apply Measurable.ennreal_tsum
  intro k
  by_cases h : time n k ≤ t
  · simp only [if_pos h]
    exact (hj.comp ((continuous_eval_const _).measurable.prodMk
      (continuous_eval_const _).measurable)).indicator (first_meas _ _ _ _)
  simp only [if_neg h]
  exact measurable_const

theorem sample_at (hk : f ∈ first 0 x n k) (ht : time n k ≤ t) (J : ℝ → ℝ → ℝ≥0∞) :
    sample x t n J f = J (f (time n k)) (f t) := by
  rw [sample,tsum_eq_single k,if_pos ht,Set.indicator_of_mem hk]
  intro l hl
  split
  · exact Set.indicator_of_notMem (fun h => hl (first_unique h hk)) _
  rfl

theorem sample_zero (h : ¬ ∃ k, f ∈ first 0 x n k ∧ time n k ≤ t) (J : ℝ → ℝ → ℝ≥0∞) :
    sample x t n J f = 0 := by
  unfold sample
  refine Eq.trans (tsum_congr (g := fun _ => 0) ?_) tsum_zero
  intro k
  split
  · rename_i hk
    exact Set.indicator_of_notMem (fun hg => h ⟨k,hg,hk⟩) _
  rfl

theorem sample_le (x t : ℝ) (n : ℕ) {c : ℝ≥0∞} (hj : ∀ y z, J y z ≤ c) (f : Motion) :
    sample x t n J f ≤ c := by
  by_cases h : ∃ k, f ∈ first 0 x n k ∧ time n k ≤ t
  · obtain ⟨k,hk,ht⟩ := h
    rw [sample_at hk ht]
    exact hj _ _
  rw [sample_zero h]
  exact bot_le

theorem sample_sum (x t : ℝ) (n : ℕ) (hj : Measurable (Function.uncurry J)) :
    (∫⁻ f, sample x t n J f ∂process A 2) =
      ∑' k, if time n k ≤ t then
        ∫⁻ f in first 0 x n k, J (f (time n k)) (f t) ∂process A 2 else 0 := by
  unfold sample
  rw [lintegral_tsum]
  · apply tsum_congr
    intro k
    by_cases h : time n k ≤ t
    · simp only [if_pos h,lintegral_indicator (first_meas 0 x n k)]
    simp only [if_neg h,lintegral_zero]
  intro k
  by_cases h : time n k ≤ t
  · simp only [if_pos h]
    exact ((hj.comp ((continuous_eval_const _).measurable.prodMk
      (continuous_eval_const _).measurable)).indicator (first_meas _ _ _ _)).aemeasurable
  simp only [if_neg h]
  exact aemeasurable_const

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
