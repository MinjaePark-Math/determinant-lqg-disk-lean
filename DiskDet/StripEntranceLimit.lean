import DiskDet.StripHistoryStep

/-! An entrance at zero by continuity of the centered paths, with no assumed law at positive times. -/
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

namespace Transfer
variable {b c u v : ℝ}

theorem right_zero (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, f 0 = 0 := by
  rw [rightLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff plus_meas.aemeasurable (measurableSet_eq_fun
    (continuous_eval_const (0:ℝ)).measurable measurable_const)).mpr
  change ∀ᵐ g ∂(peakMass A ha)⁻¹ • centeredMeasure A ha, plus g 0 = 0
  apply Measure.ae_smul_measure
  apply (ae_map_iff (centered_meas A ha).aemeasurable
    (measurableSet_eq_fun ((continuous_eval_const (0:ℝ)).measurable.comp plus_meas)
      measurable_const)).mpr
  exact Eventually.of_forall fun ω => by simp [plus,centered_zero]

def average (ha : a ∈ Ioo (0:ℝ) 2) (c b t : ℝ) :=
  ∫⁻ f, observable (drift a) c b (-f t) ∂(rightLaw A ha).toMeasure

theorem average_limit (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : b ≤ drift a) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (h : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => average A ha c b (v n)) atTop
      (𝓝 (∫⁻ f, ENNReal.ofReal (entrance (drift a) c b (-f t)) ∂(rightLaw A ha).toMeasure)) := by
  have hd := drift_pos ha
  have hm (n) : Measurable (fun f : Motion => observable (drift a) c b (-f (v n))) :=
    (observable_meas _ _ _).comp (continuous_eval_const _).measurable.neg
  refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (drift a/b))
    hm ?_ (by simp) ?_
  · intro n
    filter_upwards [right_neg A ha (hv n)] with f hf
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (div_pos hd hb).le
      (ratio_le hd hc hb hl (neg_pos.mpr hf)))
  filter_upwards [ae_all_iff.mpr (fun n => right_neg A ha (hv n))] with f hf
  have hx := (entrance_cont hd hb c).continuousAt.tendsto.comp
    (f.continuous.continuousAt.tendsto.comp h).neg
  refine (ENNReal.tendsto_ofReal hx).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,entrance,if_neg (neg_pos.mpr (hf n)).ne',observable]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
