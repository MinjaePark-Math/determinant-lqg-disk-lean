import DiskDet.StripPathBound

/-! The pinned Gaussian shift and the path correction can be controlled
on the original free-field probability space without reflection. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

namespace Fixed
open DiameterGreen.Grid
variable (A : SmoothBasis) {a : ℝ}

def shiftCost (a : ℝ) (x : FreeSample) :=
  gauge A a x * ENNReal.ofReal (exp (2 * DiameterGreen.Grid.budget A x))

theorem shiftCost_meas (a : ℝ) : Measurable (shiftCost A a) := by
  have hm : Measurable (DiameterGreen.Grid.budget A) :=
    (allowance_meas A).ennreal_toReal.log.div_const _
  exact (gauge_meas A a).mul (measurable_const.mul hm).exp.ennreal_ofReal

def pinExpense (b : ℝ) (x : FreeSample) :=
  ENNReal.ofReal (exp (b * fullMean A 0 1 x))

theorem expense_meas (b : ℝ) : Measurable (pinExpense A b) := by
  have hm : Measurable (fullMean A 0 1) := by
    simpa only [DiameterGreen.meanAt,exp_zero] using DiameterGreen.mean_meas A 0
  exact (measurable_const.mul hm).exp.ennreal_ofReal

theorem expense_finite (b : ℝ) :
    (∫⁻ x, pinExpense A b x ∂freeSource) ≠ ∞ := by
  have he := mgf_gaussianReal (full_gaussian A 0 one_pos) b
  have hi : Integrable (fun x => exp (b * fullMean A 0 1 x)) freeSource :=
    mgf_pos_iff.mp (he.symm ▸ exp_pos _)
  unfold pinExpense
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem shift_le (ha : a ∈ Ioo (0:ℝ) 2) {x : FreeSample} (hx : allowance A x ≠ ∞) :
    shiftCost A a x ^ (21/4:ℝ) ≤ pinExpense A (-(21/2)) x + allowance A x := by
  let y := fullMean A 0 1 x
  let b := DiameterGreen.Grid.budget A x
  have hb : 1 ≤ b := budget_one hx
  rw [shiftCost,gauge,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  change ENNReal.ofReal (exp ((-(a/2)*y + 2*b)*(21/4))) ≤ _
  rcases le_total (-(a/2)*y) (2*b) with h|h
  · apply le_add_left
    have hp : 0 < (allowance A x).toReal := ENNReal.toReal_pos
      (by unfold allowance; positivity) hx
    refine le_trans ?_ (ENNReal.ofReal_toReal_le (a := allowance A x))
    apply ENNReal.ofReal_le_ofReal
    apply (le_log_iff_exp_le hp).mp
    change _ ≤ log (allowance A x).toReal
    have he : log (allowance A x).toReal = 21*b := by unfold b DiameterGreen.Grid.budget; ring
    linarith
  · apply le_add_right
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    change _ ≤ -(21/2)*y
    have hy : y ≤ 0 := by nlinarith [ha.1]
    nlinarith [ha.2]

theorem shift_finite :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {a : ℝ}, a ∈ Ioo (0:ℝ) 2 →
      (∫⁻ x, shiftCost A a x ^ (21/4:ℝ) ∂freeSource) ≤ M := by
  refine ⟨∫⁻ x, pinExpense A (-(21/2)) x + allowance A x ∂freeSource,?_,?_⟩
  · rw [lintegral_add_left (expense_meas A _)]
    exact ENNReal.add_ne_top.mpr ⟨expense_finite A _,allowance_int A⟩
  · intro a ha
    exact lintegral_mono_ae ((ae_lt_top (allowance_meas A) (allowance_int A)).mono
      fun x hx => shift_le A ha hx.ne)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
