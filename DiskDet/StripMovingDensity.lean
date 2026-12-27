import DiskDet.StripMovingLengthBase

/-! Cancellation of the random scalar and the conformal Jacobian in all boundary densities. -/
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
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)

open Original

theorem density_measurable (a : ℝ) (ω : Ω) (g : Motion) :
    Measurable (densityAt A a ω g) := by
  have ht : Measurable (fun u : B => time u.val) :=
    (measurable_const.add measurable_subtype_coe).norm.log.sub
      (measurable_const.sub measurable_subtype_coe).norm.log
  have hj : Measurable (fun u : B => Radius.jac u.val) :=
    (measurable_const.sub (measurable_const.add measurable_subtype_coe).norm.log).sub
      (measurable_const.sub measurable_subtype_coe).norm.log
  exact (measurable_const.mul ((((g.continuous.measurable.comp ht).sub
    ((path A ω).continuous.measurable.comp ht)).sub measurable_const).add
      (measurable_const.mul hj))).exp.ennreal_ofReal

theorem density_change (t : Triple) (a b : ℝ) : ∀ᵐ ω ∂freeSource, ∀ g : Motion, ∀ u : B,
    regular u →
    let v := TripleAction.circle (image t b) t u
    Palm.stretch a (-(dilation b).scalar ω.2) *
      (multiplier a t (image t b) (rim v) *
        densityAt A a (move A (dilation b) ω) (along b g) v) = densityAt A a ω g u := by
  filter_upwards [all_times A b,anchor A b] with ω hp hm g u hu
  intro v
  have hv : regular v := (regular_iff t b u).mpr hu
  have hvl : ‖v.val‖ ≤ 1 := (rim v).property.le
  have he : normalize t (image t b) v.val = u.val :=
    normalize_inverse _ _ (rim u).property.le
  have ht := translate_clock t b hvl hv.1 hv.2
  have hj := (chords t b hvl hv.1 hv.2).2
  rw [he] at ht hj
  have hc : changeAt A a (move A (dilation b) ω) (along b g) v.val =
      changeAt A a ω g u.val + (dilation b).scalar ω.2 +
        boundaryCharge a * logTerm t (image t b) v.val := by
    rw [changeAt,changeAt,hp,hm,ht,← hj,
      show along b g (time v.val) = g (b + time v.val) by
        change g (time v.val + b) = _
        rw [add_comm]]
    ring
  rw [densityAt,densityAt,hc,multiplier,Palm.stretch,Palm.stretch,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add]
  change ENNReal.ofReal (exp (a/2 * (-(dilation b).scalar ω.2) +
    (a/2 * (-(boundaryCharge a * logTerm t (image t b) v.val)) + _))) = _
  congr 2
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
