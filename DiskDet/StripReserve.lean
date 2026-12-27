import DiskDet.StripCircleMoment

/-! Moment reserve for changes of Gaussian pin. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
open Sobolev RadialWeak NearCritical Block
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance : Nonempty B := ⟨unitMark⟩
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

namespace Reserve
variable {p : ℝ}

theorem fractional_bound (hpos : 0 < p) (hub : p ≤ 7/8) {X : ℝ≥0∞} (hX : X ≠ ∞) {h : ℝ} (hp : 0 ≤ h) :
    X ^ p ≤ ENNReal.ofReal (exp h) + ENNReal.ofReal (exp (-h/8))*X := by
  by_cases hz : X = 0
  · rw [hz,ENNReal.zero_rpow_of_pos (hpos)]
    exact zero_le _
  have hr := ENNReal.toReal_pos hz hX
  have he : X = ENNReal.ofReal (exp (log X.toReal)) := by
    rw [exp_log hr,ENNReal.ofReal_toReal hX]
  conv_lhs => rw [he,ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  rcases le_total (log X.toReal) h with ht|ht
  · exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith)))
  refine le_add_left ?_
  conv_rhs => rw [he,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by nlinarith))

def allowance (m : ℕ) := ENNReal.ofReal (exp (1/8-(m:ℝ)/8))

theorem first_grid (hpos : 0 < p) (hub : p ≤ 7/8) {x : Ω} (hx : ∃ m, x ∈ goodGrid m) {F : Ω → ℝ≥0∞} (hf : F x ≠ ∞) :
    (F x)^p ≤ 1 + gridDebt x + ∑' m : ℕ, allowance m * (goodGrid m).indicator F x := by
  classical
  let m := Nat.find hx
  have hm : x ∈ goodGrid m := Nat.find_spec hx
  refine le_trans ?_ (add_le_add (le_refl _) (ENNReal.le_tsum
    (f := fun i => allowance i * (goodGrid i).indicator F x) m))
  dsimp only
  rw [indicator_of_mem hm]
  cases h : m with
  | zero =>
    have hh := fractional_bound hpos hub hf (le_refl (0:ℝ))
    rw [exp_zero,ENNReal.ofReal_one] at hh
    refine hh.trans (add_le_add (le_add_right le_rfl) (mul_le_mul_of_nonneg_right ?_ (zero_le _)))
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by norm_num))
  | succ j =>
    have hn : x ∉ goodGrid j := Nat.find_min hx (show j < m by omega)
    refine (fractional_bound hpos hub hf (Nat.cast_nonneg j)).trans ?_
    refine add_le_add (le_add_left (debt_fails hn)) ?_
    rw [allowance,Nat.cast_succ,show (1:ℝ)/8 - (j+1)/8 = -j/8 by ring]

theorem allowance_sum :
    (∑' m : ℕ, allowance m * ENNReal.ofReal (exp (3/64*(m:ℝ)))) ≠ ∞ := by
  have hs : Summable (fun m : ℕ => exp (1/8) * exp (-(5:ℝ)/64) ^ m) :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun m => ?_)
  rw [allowance,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_nat_mul,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem fractional_moment (hpos : 0 < p) (hub : p ≤ 7/8) {C : ℝ≥0∞} (hc : C ≠ ∞) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {F : Ω → ℝ≥0∞}, Measurable F → (∀ x, F x ≠ ∞) →
      (∀ m : ℕ, (∫⁻ x in goodGrid m, F x ∂Pstd) ≤ C * ENNReal.ofReal (exp (3/64*(m:ℝ)))) →
      (∫⁻ x, (F x)^p ∂Pstd) ≤ D := by
  refine ⟨1 + (∫⁻ x, gridDebt x ∂Pstd) +
    C * (∑' m : ℕ, allowance m * ENNReal.ofReal (exp (3/64*(m:ℝ)))),
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,gridDebt_finite⟩,
      ENNReal.mul_ne_top hc allowance_sum⟩,?_⟩
  intro F hm hf h
  have hg (m) : Measurable (fun x => allowance m * (goodGrid m).indicator F x) :=
    measurable_const.mul (hm.indicator (goodGrid_meas m))
  refine (lintegral_mono_ae (goodGrid_ae.mono fun x hx => first_grid hpos hub hx (hf x))).trans ?_
  rw [lintegral_add_left (measurable_const.add gridDebt_meas),lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_tsum (fun m => (hg m).aemeasurable),
    ← ENNReal.tsum_mul_left]
  apply add_le_add le_rfl
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [lintegral_const_mul _ (hm.indicator (goodGrid_meas m)),lintegral_indicator (goodGrid_meas m),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h m) (zero_le _)

theorem circle_fractional (hpos : 0 < p) (hub : p ≤ 7/8) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      (∫⁻ x, sizeOfChaos (scaledChaos ha hb) x ^ p ∂Pstd) ≤ D := by
  obtain ⟨C,hC,hgrid⟩ := circle_grid_growth
  obtain ⟨D,hD,hd⟩ := fractional_moment hpos hub hC
  refine ⟨D,hD,?_⟩
  intro a ha hb hh
  refine hd (size_meas (scaled_meas ha hb)) (fun x => measure_ne_top _ _) ?_
  intro m
  change (∫⁻ x in goodGrid m, (criticalScale a:ℝ≥0∞) *
    sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (sub_measurable_limit ha hb))]
  refine (mul_le_mul_of_nonneg_left (hgrid m ha hb hh) (zero_le _)).trans ?_
  have hp := sub_pos.mpr hb
  rw [← mul_assoc,show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_of_le_one_left (zero_le _)
  apply ENNReal.ofReal_le_one.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end Reserve
end DiskDet.TripleAction.Palm.MarkLimit
