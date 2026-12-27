import DiskDet.StripPinnedLength

/-! Local control of the background charge on a central band. -/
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

open Semicircle Real
namespace Fixed

variable {a : ℝ}

theorem jac_upper {u : BoundaryPoint} (h : side 0 u) : jac u.val ≤ log 2 + 1 := by
  have ht := h.2.2.2
  rw [Nat.cast_zero,zero_add,time,abs_lt] at ht
  have htr : 2 ≤ ‖1+u.val‖ + ‖1-u.val‖ := by
    have hh := norm_add_le (1+u.val) (1-u.val)
    rw [show 1+u.val+(1-u.val) = (2:ℂ) by ring] at hh
    simpa using hh
  unfold jac
  rcases le_total 1 ‖1+u.val‖ with hh|hh
  · linarith [log_nonneg hh]
  · linarith [log_nonneg (show 1 ≤ ‖1-u.val‖ by linarith)]

def weight (a : ℝ) (u : BoundaryPoint) :=
  ENNReal.ofReal (exp (a/2 * boundaryCharge a * jac u.val))

theorem weight_meas (a : ℝ) : Measurable (weight a) := by
  unfold weight jac
  fun_prop

def cap := ENNReal.ofReal (exp (2 * (log 2 + 1)))

theorem weight_upper (ha : a ∈ Ioo (0:ℝ) 2) {u : BoundaryPoint} (h : side 0 u) :
    weight a u ≤ cap := by
  have hx : a/2 * boundaryCharge a = 1 + a^2/4 := by
    unfold boundaryCharge
    field_simp [ha.1.ne']
    ring
  rw [weight,hx]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left (jac_upper h) (by positivity : 0 ≤ 1 + a^2/4)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [ha.1,ha.2])
      (by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]))

def conventionBound := ENNReal.ofReal (2 * π * exp |varianceOffset|)

theorem factor_upper (ha : a ∈ Ioo (0:ℝ) 2) :
    ENNReal.ofReal (lengthFactor a) ≤ conventionBound := by
  apply ENNReal.ofReal_le_ofReal
  unfold lengthFactor
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (le_abs_self varianceOffset)
    (by positivity : 0 ≤ a^2/8)).trans ?_
  exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [ha.1,ha.2])

def center (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (x : FreeSample) :=
  ∫⁻ u in {u | side 0 u}, weight a u ∂((pinned A ha x).map rim.symm)

theorem side_meas (k : ℕ) : MeasurableSet {u | side k u} := by
  have ht : Measurable (fun u : BoundaryPoint => |time u.val|) := by unfold time; fun_prop
  have hp : Measurable (fun u : BoundaryPoint => (1:ℂ)+u.val) := by fun_prop
  have hn : Measurable (fun u : BoundaryPoint => (1:ℂ)-u.val) := by fun_prop
  exact ((measurableSet_eq_fun hp (measurable_const (a := 0))).compl).inter
    (((measurableSet_eq_fun hn (measurable_const (a := 0))).compl).inter
      ((measurableSet_le (measurable_const (a := (k:ℝ))) ht).inter
        (measurableSet_lt ht (measurable_const (a := (k:ℝ)+1)))))

theorem center_meas (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (center A ha) := by
  unfold center
  simp_rw [← lintegral_indicator (side_meas 0)]
  exact (Measure.measurable_lintegral ((weight_meas a).indicator (side_meas 0))).comp
    ((Measure.measurable_map _ rim.symm.continuous.measurable).comp (pinned_meas A ha))

theorem center_upper (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂freeSource, center A ha x ≤ cap * conventionBound * baseMass A ha x := by
  filter_upwards [pinned_mass A ha] with x hx
  let μ := (pinned A ha x).map rim.symm
  have hm := side_meas 0
  change (∫⁻ u in {u | side 0 u}, weight a u ∂μ) ≤ _
  refine (setLIntegral_mono' hm (fun _ h => weight_upper ha h)).trans ?_
  rw [setLIntegral_const,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  refine (measure_mono (subset_univ _)).trans ?_
  rw [Measure.map_apply rim.symm.continuous.measurable MeasurableSet.univ,preimage_univ,hx]
  exact mul_le_mul_of_nonneg_right (factor_upper ha) (zero_le _)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
