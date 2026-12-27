import DiskDet.StripJointTest

/-! Two finite measures for the history and the independent candidate continuation. -/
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

variable {G H : Motion → ℝ≥0∞}

namespace Joint
open scoped BoundedContinuousFunction

def openMass (a t : ℝ) (f : Motion) := process A a (stay (-f t))

theorem open_eq (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) (f : Motion) :
    (openMass A a t f).toReal = alive a t f := remain_eq A ha (-f t)

theorem open_meas (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) : Measurable (openMass A a t) := by
  have he : openMass A a t = fun f => ENNReal.ofReal (alive a t f) := by
    funext f
    rw [← open_eq A ha,openMass,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he]
  exact (alive_cont _ _).measurable.ennreal_ofReal

def weighted (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) :=
  ((rightLaw A ha).toMeasure.withDensity (openMass A a t)).map (splitAt t)

instance weighted_finite (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) : IsFiniteMeasure (weighted A ha t) := by
  haveI : IsFiniteMeasure ((rightLaw A ha).toMeasure.withDensity (openMass A a t)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) (fun _ => prob_le_one))
      (by simp)
  unfold weighted
  infer_instance

def allowed (t : ℝ) : Set (Motion × Motion) := {z | z.2 ∈ stay (-z.1 t)}

theorem allowed_meas (t : ℝ) : MeasurableSet (allowed t) := by
  have hc : IsClosed (allowed t) := by
    change IsClosed {z : Motion × Motion | ∀ s : ℝ, 0 ≤ s → z.2 s ≤ -z.1 t}
    simp only [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((continuous_eval_const _).comp continuous_snd)
        ((continuous_eval_const _).comp continuous_fst).neg
  exact hc.measurableSet

def linked (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) :=
  (((rightLaw A ha).toMeasure.map (history t)).prod (process A a)).restrict (allowed t)

instance linked_finite (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) : IsFiniteMeasure (linked A ha t) := by
  unfold linked
  infer_instance

variable {J : Motion × Motion → ℝ≥0∞}

theorem weighted_eval (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) (hj : Measurable J) :
    (∫⁻ z, J z ∂weighted A ha t) =
      ∫⁻ f, openMass A a t f * J (splitAt t f) ∂(rightLaw A ha).toMeasure := by
  rw [weighted,lintegral_map hj (split_meas t),
    lintegral_withDensity_eq_lintegral_mul _ (open_meas A ha t)
      (show Measurable (fun f => J (splitAt t f)) from hj.comp (split_meas t))]
  rfl

theorem linked_eval (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 ≤ t) (hj : Measurable J) :
    (∫⁻ z, J z ∂linked A ha t) =
      ∫⁻ f, ∫⁻ g in stay (-f t), J (history t f,g) ∂process A a ∂(rightLaw A ha).toMeasure := by
  have hm := hj.indicator (allowed_meas t)
  rw [linked,← lintegral_indicator (allowed_meas t),lintegral_prod _ hm.aemeasurable,
    lintegral_map hm.lintegral_prod_right' (history_meas t)]
  apply lintegral_congr
  intro f
  rw [← hist_eval ht f,← lintegral_indicator (stay_closed _).measurableSet]
  rfl

end Joint

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
