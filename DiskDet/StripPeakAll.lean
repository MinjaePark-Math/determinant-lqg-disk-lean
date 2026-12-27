import DiskDet.StripSegmentCover

/-! The mass defining the centered trajectory is finite throughout the subcritical parameter range. -/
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


theorem peakMass_finite_all (ha : a ∈ Ioo (0:ℝ) 2) : peakMass A ha ≠ ∞ := by
  let d := drift a
  let r := d⁻¹
  have hd : 0 < d := TripleAction.Strip.Radius.drift_pos ha
  have hr : 0 < r := inv_pos.mpr hd
  let S := Finset.range (⌊1/r^2⌋₊ + 1)
  let f := fun (j : ℕ) => segmentCost A d r (j*r^2)
  have hi : (∫⁻ ω, ∑ j ∈ S, f j ω ∂freeSource) ≠ ∞ := by
    rw [lintegral_finset_sum S (fun _ _ => segmentCost_meas A _ _ _)]
    exact (ENNReal.sum_lt_top.mpr (fun _ _ => (segmentCost_int A d _ hr).lt_top)).ne
  refine ne_top_of_le_ne_top hi (lintegral_mono fun ω => ?_)
  by_cases h : peakTime A ha ω ∈ Icc (0:ℝ) 1
  · obtain ⟨j,hj,hs⟩ := segment_cover hr h
    rw [peakWeight,indicator_of_mem h]
    refine le_trans ?_ ((segment_bound A hd hr (mul_inv_cancel₀ hd.ne') ω hs).trans
      (Finset.single_le_sum (f := fun i => f i ω) (fun _ _ => zero_le _) hj))
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hd.le (abs_nonneg _))) hd.le
  rw [peakWeight,indicator_of_notMem h]
  exact zero_le _

end DiskDet.DiameterGreen.Grid
