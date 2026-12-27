import DiskDet.StripTiltDirection

/-! Cancel the Gaussian shift before taking the integral. -/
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
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

def corrected (a r u : ℝ) (D : Set ℝ) (p : Ω × ℝ) :=
  ENNReal.ofReal (exp (-(a/2) * u * L.response r p.2)) * raw A a r D p

theorem corrected_meas (a u : ℝ) (hr : 0 < r) {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (L.corrected a r u D) :=
  (measurable_const.mul ((L.response_meas hr).comp measurable_snd)).exp.ennreal_ofReal.mul
    (raw_meas A a hr hd)

def adjustedMass (a r u : ℝ) (D : Set ℝ) := Sampling.total volume (L.corrected a r u D)

theorem adjusted_meas (a u : ℝ) (hr : 0 < r) {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (L.adjustedMass a r u D) :=
  (L.corrected_meas a u hr hd).lintegral_prod_right'

theorem adjusted_law (a u : ℝ) (hr : 0 < r) {D : Set ℝ} (hd : MeasurableSet D) :
    (L.law u).map (L.adjustedMass a r u D) = freeSource.map (windowMass A a r D) := by
  apply Sampling.compare_lines (L.corrected_meas a u hr hd) (raw_meas A a hr hd)
  intro n t ht
  let X := fun i => difference A (t i) r
  let H := fun y : Fin n → ℝ => fun i => D.indicator (fun x => profile a r x (y i)) (t i)
  have hm : Measurable H := by
    apply measurable_pi_lambda
    intro i
    by_cases h : t i ∈ D
    · simp only [H,indicator_of_mem h,profile]
      fun_prop
    simp only [H,indicator_of_notMem h]
    exact measurable_const
  have hc := family_shift (X := X) (fun _ => diff_meas A _ _)
    (fun i => diff_linear A (ht i) hr) L.hm L.linear u
  have he := congrArg (Measure.map H) hc
  have hX : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ fun _ => diff_meas A _ _
  have hZ : Measurable (fun ω i => X i ω - u * covariance (X i) L.Y freeSource) :=
    measurable_pi_lambda _ fun _ => (diff_meas A _ _).sub measurable_const
  rw [Measure.map_map hm hZ,Measure.map_map hm hX] at he
  have h₀ := ae_all_iff.mpr (fun i => fieldDiff_ae A hr (ht i))
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [(L.ac u).ae_le h₀] with ω hw
    funext i
    by_cases h : t i ∈ D
    · simp only [corrected,raw,indicator_of_mem h,H,Function.comp_apply,profile,X]
      rw [show fieldDiff A r (ω,t i) = _ from hw i,L.response_eq (ht i) hr,
        mul_left_comm,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 3
      ring
    simp [corrected,raw,H,h]
  filter_upwards [h₀] with ω hw
  funext i
  by_cases h : t i ∈ D <;> simp [H,X,raw,h,show fieldDiff A r (ω,t i) = _ from hw i]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
