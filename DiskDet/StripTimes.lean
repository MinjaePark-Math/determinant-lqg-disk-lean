import DiskDet.StripProfile
import DiskDet.StripLateral

/-! The same trajectory is used in the interior of the disk and on both
boundary arcs. Only the extension outside each band is artificial. -/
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

namespace Fixed

def side (k : ℕ) (u : BoundaryPoint) : Prop :=
  1 + u.val ≠ 0 ∧ 1 - u.val ≠ 0 ∧ (k:ℝ) ≤ |time u.val| ∧ |time u.val| < (k:ℝ)+1

def floorRatio (k : ℕ) := Real.exp (-((k:ℝ)+1))

def stopped (k : ℕ) (u : BoundaryPoint) : ℝ :=
  Real.log (max ‖1+u.val‖ (floorRatio k * ‖1-u.val‖)) -
  Real.log (max ‖1-u.val‖ (floorRatio k * ‖1+u.val‖))

theorem stopped_cont (k : ℕ) : Continuous (stopped k) := by
  have hp : 0 < floorRatio k := Real.exp_pos _
  have h₁ : Continuous (fun u : BoundaryPoint => ‖1 + u.val‖) :=
    (continuous_const.add continuous_subtype_val).norm
  have h₂ : Continuous (fun u : BoundaryPoint => ‖1 - u.val‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  have h (u : BoundaryPoint) : 0 < ‖1+u.val‖ ∨ 0 < ‖1-u.val‖ := by
    by_cases hu : 1 - u.val = 0
    · left
      rw [← sub_eq_zero.mp hu]
      norm_num
    exact .inr (norm_pos_iff.mpr hu)
  refine ((h₁.max (continuous_const.mul h₂)).log ?_).sub
    ((h₂.max (continuous_const.mul h₁)).log ?_)
  · intro u
    exact ne_of_gt (lt_max_iff.mpr ((h u).imp_right (mul_pos hp)))
  · intro u
    exact ne_of_gt (lt_max_iff.mpr ((h u).symm.imp_right (mul_pos hp)))

theorem stopped_eq {k : ℕ} {u : BoundaryPoint} (h : side k u) :
    stopped k u = time u.val := by
  obtain ⟨hp,hm,_,ht⟩ := h
  have h₁ := norm_pos_iff.mpr hp
  have h₂ := norm_pos_iff.mpr hm
  rw [time,abs_lt] at ht
  have hlo : floorRatio k * ‖1-u.val‖ ≤ ‖1+u.val‖ := by
    rw [floorRatio,← Real.log_le_log_iff (mul_pos (Real.exp_pos _) h₂) h₁,
      Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp]
    linarith
  have hhi : floorRatio k * ‖1+u.val‖ ≤ ‖1-u.val‖ := by
    rw [floorRatio,← Real.log_le_log_iff (mul_pos (Real.exp_pos _) h₁) h₂,
      Real.log_mul (Real.exp_pos _).ne' h₁.ne',Real.log_exp]
    linarith
  rw [stopped,max_eq_left hlo,max_eq_left hhi]
  rfl

def age (k : ℕ) (u : BoundaryPoint) : ℝ≥0 :=
  max k (|stopped k u|).toNNReal

theorem age_eq {k : ℕ} {u : BoundaryPoint} (h : side k u) :
    (age k u : ℝ) = |time u.val| := by
  rw [age,NNReal.coe_max,NNReal.coe_natCast,Real.coe_toNNReal _ (abs_nonneg _),
    stopped_eq h,max_eq_right h.2.2.1]

def paths : Paths Trajectory where
  clock := age
  after _ _ := le_max_left _ _
  continuous_time k :=
    continuous_const.max (continuous_real_toNNReal.comp (stopped_cont k).abs)
  noise k z := z.1 (stopped k z.2)
  measurable k := (show Continuous (fun z : Trajectory × BoundaryPoint =>
    z.1 (stopped k z.2)) from continuous_fst.eval ((stopped_cont k).comp continuous_snd)).measurable
  continuous k t := t.continuous.comp (stopped_cont k)

theorem radial_eq {S : Type} [MeasurableSpace S] (l : Lateral S) (a : ℝ)
    (w : Trajectory) {k : ℕ} {u : BoundaryPoint} (h : side k u) :
    (paths.bands l a).density a k (w,u) =
      ENNReal.ofReal (Real.exp (a/2 * radialValue (drift a) w (time u.val))) := by
  change ENNReal.ofReal (Real.exp (-(a/2) *
    size (translate (drift a * (age k u : ℝ)) (w (stopped k u))))) = _
  rw [age_eq h,stopped_eq h,radialValue,neg_mul,mul_neg]

end Fixed
end Radius
end DiskDet.TripleAction.Strip
