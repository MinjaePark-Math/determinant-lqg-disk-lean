import DiskDet.StripSurvivalSides

/-! The probability of survival on the time grid has an exact square-root asymptotic. -/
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

theorem places_card (n : ℕ) : (places n).card = n+2 := by
  rw [places,Int.card_Icc]
  omega

theorem unit_square (a : ℝ) (n : ℕ) :
    (total A a n (testPair 1 1)).toReal = ((n:ℝ)+2) * (survival A a n).toReal ^ 2 := by
  rw [unit_eq,past_eq,places_card,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_mul,sq]
  push_cast
  rfl

theorem survival_rate (ha : a ∈ Ioo (0:ℝ) 2) :
    Tendsto (fun n : ℕ => √((n:ℝ)+2) * (survival A a n).toReal) atTop
      (𝓝 (√(peakMass A ha).toReal)) := by
  have h := (ENNReal.tendsto_toReal (peakMass_finite_all A ha)).comp (unit_limit A ha)
  refine (continuous_sqrt.continuousAt.tendsto.comp h).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,unit_square,Real.sqrt_mul (show 0 ≤ (n:ℝ)+2 by positivity),
    Real.sqrt_sq ENNReal.toReal_nonneg]

theorem survival_zero (ha : a ∈ Ioo (0:ℝ) 2) :
    Tendsto (survival A a) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √((n:ℝ)+2)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (b^2))]
      with n hn
    exact (le_abs_self b).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith))
  have ht := (survival_rate A ha).div_atTop h
  have he : Tendsto (fun n => (survival A a n).toReal) atTop (𝓝 0) :=
    ht.congr' (Eventually.of_forall fun n => mul_div_cancel_left₀ _ (by positivity))
  have hf (n) := ((survival_le A a n).trans_lt ENNReal.one_lt_top).ne
  simpa only [ENNReal.ofReal_toReal (hf _),ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal he

theorem instant_cross (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ g ∂process A a, ∃ t : ℝ, 0 ≤ t ∧ 0 < g t := by
  have h : process A a (⋂ n, future n) ≤ 0 := by
    apply ge_of_tendsto' (survival_zero A ha)
    exact fun n => measure_mono (iInter_subset _ n)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h)] with g hg
  by_contra! hn
  apply hg
  refine mem_iInter.mpr fun n j hj => hn _ ?_
  exact (tick_zero n).symm.trans_le ((tick_strict n).monotone hj)

end Contest
end DiskDet.DiameterGreen.Grid
