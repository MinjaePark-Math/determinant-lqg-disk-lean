import DiskDet.StripSublinear

/-! A drifted sample has a finite maximum attained in the interior of the strip. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

def height (a : ℝ) (ω : FreeSample) (t : ℝ) := path A ω t - drift a * |t|

theorem height_cont (a : ℝ) (ω : FreeSample) : Continuous (height A a ω) :=
  (path A ω).continuous.sub (continuous_const.mul continuous_id.abs)

theorem height_meas (a t : ℝ) : Measurable (fun ω => height A a ω t) :=
  (eval_meas A t).sub measurable_const

theorem negative_ends {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∃ n : ℕ, ∀ t : ℝ, (n:ℝ) < |t| →
      height A a ω t ≤ -(drift a / 2) * |t| := by
  filter_upwards [sublinear A (half_pos (drift_pos ha))] with ω h
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun t ht => ?_⟩
  rw [height]
  linarith only [le_abs_self (path A ω t),hn t ht]

theorem maximum_exists {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∃ s, 0 ≤ height A a ω s ∧ ∀ t, height A a ω t ≤ height A a ω s := by
  filter_upwards [negative_ends A ha,path_zero A] with ω h hz
  obtain ⟨n,hn⟩ := h
  have h0 : (0:ℝ) ∈ Icc (-(n:ℝ)) (n:ℝ) := ⟨by simp,by simp⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ (height_cont A a ω).continuousOn
  have hs0 : 0 ≤ height A a ω s := by simpa [height,hz] using hs h0
  refine ⟨s,hs0,fun t => ?_⟩
  rcases le_or_gt |t| (n:ℝ) with ht|ht
  · exact hs (abs_le.mp ht)
  exact (hn t ht).trans ((mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (drift_pos ha)).le) (abs_nonneg _)).trans hs0)

end DiskDet.DiameterGreen.Grid
