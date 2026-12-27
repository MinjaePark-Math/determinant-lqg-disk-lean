import DiskDet.StripStayCut

/-! The surviving trajectory up to a fixed time is weighted by its survival probability from the endpoint. -/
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

variable {G H : Motion → ℝ≥0∞}

def live (x t : ℝ) := history t ⁻¹' stay x

theorem live_meas (x t : ℝ) : MeasurableSet (live x t) :=
  (stay_closed _).measurableSet.preimage (history_meas _)

theorem live_iff (ht : 0 ≤ t) : f ∈ live x t ↔ ∀ s ∈ Icc (0:ℝ) t, f s ≤ x := by
  change history t f ∈ stay x ↔ _
  constructor
  · intro h s hs
    simpa only [history,ContinuousMap.coe_mk,abs_of_nonneg hs.1,min_eq_left hs.2] using h s hs.1
  intro h s _
  exact h (min |s| t) ⟨le_min (abs_nonneg _) ht,min_le_right _ _⟩

theorem inner_pass (a x t : ℝ) (H : Motion → ℝ≥0∞) (p : Motion) :
    (∫⁻ g, (passes x t).indicator (H ∘ Prod.fst) (p,g) ∂process A a) =
      (stay x).indicator (fun u => H u * process A a (stay (x - u t))) p := by
  by_cases h : p ∈ stay x
  · rw [Set.indicator_of_mem h]
    have he : (fun g => (passes x t).indicator (H ∘ Prod.fst) (p,g)) =
        (stay (x - p t)).indicator (fun _ => H p) := by
      funext g
      by_cases hg : g ∈ stay (x - p t)
      · rw [Set.indicator_of_mem (show (p,g) ∈ passes x t from ⟨h,hg⟩),Set.indicator_of_mem hg]
        rfl
      rw [Set.indicator_of_notMem (show (p,g) ∉ passes x t from fun h₀ => hg h₀.2),
        Set.indicator_of_notMem hg]
    rw [he,lintegral_indicator (stay_closed _).measurableSet,lintegral_const,
      Measure.restrict_apply_univ]
  rw [Set.indicator_of_notMem h]
  have he (g) : (p,g) ∉ passes x t := fun h₀ => h h₀.1
  simp only [Set.indicator_of_notMem (he _),lintegral_zero]

theorem survive_test (a x : ℝ) (ht : 0 ≤ t) (hh : Measurable H) :
    (∫⁻ f in stay x, H (history t f) ∂process A a) =
      ∫⁻ f in live x t, H (history t f) * process A a (stay (x - f t)) ∂process A a := by
  have hm : Measurable (H ∘ Prod.fst : Motion × Motion → ℝ≥0∞) := hh.comp measurable_fst
  have hj : Measurable ((passes x t).indicator (H ∘ Prod.fst)) :=
    hm.indicator (passes_meas x t)
  have he := lintegral_map hm (split_meas t) (μ := (process A a).restrict (stay x))
  rw [split_stay A a x ht,← lintegral_indicator (passes_meas x t),
    lintegral_prod _ hj.aemeasurable,lintegral_map hj.lintegral_prod_right' (history_meas t)] at he
  refine he.symm.trans ?_
  rw [← lintegral_indicator (live_meas _ _)]
  apply lintegral_congr
  intro f
  rw [inner_pass]
  by_cases h : f ∈ live x t
  · rw [Set.indicator_of_mem (show history t f ∈ stay x from h),Set.indicator_of_mem h,
      hist_eval ht]
  rw [Set.indicator_of_notMem (show history t f ∉ stay x from h),Set.indicator_of_notMem h]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
