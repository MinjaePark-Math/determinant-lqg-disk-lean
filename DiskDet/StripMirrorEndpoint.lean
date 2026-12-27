import DiskDet.StripStayExpectation

/-! An endpoint observed after a deterministic cut may be reflected about its value at the cut. -/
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

theorem white (ht : 0 ≤ t) :
    (process A 2).map (fun f => f t) = gaussianReal 0 (2 * |t|.toNNReal) := by
  rw [process,Measure.map_map (continuous_eval_const _).measurable
    (plus_meas.comp (origin_meas A 2))]
  convert (path_law A t).map_eq using 2
  funext ω
  rw [Function.comp_apply,process_eval A _ _ ht,walk,drift_zero]
  ring

theorem symmetric (ht : 0 ≤ t) :
    (process A 2).map (fun f => f t) = (process A 2).map (fun f => -f t) := by
  rw [← show Neg.neg ∘ (fun f : Motion => f t) = (fun f => -f t) from rfl,
    ← Measure.map_map measurable_neg (continuous_eval_const _).measurable,white A ht,
    gaussianReal_map_neg,neg_zero]

theorem flip (ht : 0 ≤ t) (hF : Measurable F) (y : ℝ) :
    (∫⁻ f, F (y + f t) ∂process A 2) = ∫⁻ f, F (y + -f t) ∂process A 2 := by
  have hm : Measurable (fun r => F (y + r)) := hF.comp (measurable_const.add measurable_id)
  rw [← lintegral_map hm (continuous_eval_const t).measurable,symmetric A ht,
    lintegral_map hm (show Measurable (fun f : Motion => -f t) from
      (continuous_eval_const t).measurable.neg)]

theorem split_eval (hst : s ≤ t) (f : Motion) :
    restart s f (t-s) = f t - f s := by
  simp [restart,plus,recut,abs_of_nonneg (sub_nonneg.mpr hst)]

theorem take_cut (hs : 0 ≤ s) {D : Set Motion} (hd : MeasurableSet D)
    {J : Motion × Motion → ℝ≥0∞} (hj : Measurable J) :
    (∫⁻ f in history s ⁻¹' D, J (splitAt s f) ∂process A 2) =
    ∫⁻ p in D, ∫⁻ g, J (p,g) ∂process A 2 ∂(process A 2).map (history s) := by
  have he : history s ⁻¹' D = splitAt s ⁻¹' (Prod.fst ⁻¹' D) := rfl
  rw [he,← lintegral_map hj (split_meas s),
    ← Measure.restrict_map (split_meas s) (hd.preimage measurable_fst),
    split_product A 2 hs,← lintegral_indicator (hd.preimage measurable_fst),
    lintegral_prod _ (hj.indicator (hd.preimage measurable_fst)).aemeasurable,
    ← lintegral_indicator hd]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ D
  · simp only [Set.indicator_of_mem hp,Set.indicator_of_mem
      (show (p,_) ∈ Prod.fst ⁻¹' D from hp)]
  simp only [Set.indicator_of_notMem hp,Set.indicator_of_notMem
    (show (p,_) ∉ Prod.fst ⁻¹' D from hp),lintegral_zero]

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
