import DiskDet.StripPinCost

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

theorem cost_mass :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2),
    2-a ≤ 1/128 → (∫⁻ x, (shiftCost A a x * sizeOfChaos (scaledChaos ha.1 ha.2) x.2) ^ (3/4:ℝ) ∂freeSource) ≤ M := by
  obtain ⟨D,hD,h⟩ := Reserve.circle_fractional (by norm_num : (0:ℝ) < 7/8) le_rfl
  obtain ⟨M,hM,hmx⟩ := shift_finite A
  refine ⟨M^(1/7:ℝ) * D^(6/7:ℝ),ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD),?_⟩
  intro a ha hd
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hm := size_meas (scaled_meas ha.1 ha.2)
  refine (separate_moment freeSource (shiftCost_meas A a) (hm.comp hp.measurable)).trans ?_
  refine mul_le_mul' (ENNReal.rpow_le_rpow (hmx ha) (by norm_num))
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  exact (hp.lintegral_comp (hm.pow_const (7/8:ℝ))).le.trans (h ha.1 ha.2 hd)

theorem central_upper (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂freeSource, ((projection A).lateral a (low ha)).part 0 x univ ≤
      cap * conventionBound * (shiftCost A a x * sizeOfChaos (scaledChaos ha.1 ha.2) x.2) := by
  filter_upwards [conull_ae A,ae_lt_top (allowance_meas A) (allowance_int A),
    center_upper A ha] with x hx hf hu
  let μ := ((projection A).lateral a (low ha)).part 0 x
  let b := DiameterGreen.Grid.budget A x
  let d := ENNReal.ofReal (exp (2*b))
  have he : μ univ ≤ d * center A ha x := by
    have hz : center A ha x = (projection A).addBack a (low ha) 0 x :=
      ((projection A).recover ha x).symm
    rw [hz]
    change μ univ ≤ d * ∫⁻ u, ENNReal.ofReal (exp (a/2 * path A x (stopped 0 u))) ∂μ
    rw [← lintegral_const_mul' d _ (show d ≠ ∞ from ENNReal.ofReal_ne_top)]
    conv_lhs => rw [← one_mul (μ univ),← lintegral_const]
    apply lintegral_mono_ae
    have hloc : ∀ᵐ u ∂μ, side 0 u :=
      ((projection A).equivalent a (low ha) x 0).1.ae_le (ae_restrict_mem (side_meas 0))
    filter_upwards [hloc] with u h
    have ht : |stopped 0 u| ≤ 1 := by
      rw [stopped_eq h]
      simpa using h.2.2.2.le
    have hb : 1 ≤ b := budget_one hf.ne
    have hw : |path A x (stopped 0 u)| ≤ 2*b := DiameterGreen.Grid.path_bound hf.ne hx ht
    dsimp only [d]
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.one_le_ofReal.mpr (one_le_exp
      (by nlinarith [ha.1,ha.2,(abs_le.mp hw).1]))
  refine (he.trans (mul_le_mul_of_nonneg_left hu (zero_le d))).trans ?_
  unfold shiftCost baseMass
  unfold d b
  exact le_of_eq (by ac_rfl)

theorem central_moment :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2), 2-a ≤ 1/128 →
    (∫⁻ x, ((projection A).lateral a (low ha)).part 0 x univ ^ (3/4:ℝ) ∂freeSource) ≤ M := by
  obtain ⟨M,hM,hm⟩ := cost_mass A
  have hf : cap * conventionBound ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨(cap*conventionBound)^(3/4:ℝ)*M,ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf) hM,?_⟩
  intro a ha hd
  refine (lintegral_mono_ae ((central_upper A ha).mono fun x hx =>
    ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 3/4))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg (cap*conventionBound) _ (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)]
  exact mul_le_mul_of_nonneg_left (hm ha hd) (zero_le _)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
