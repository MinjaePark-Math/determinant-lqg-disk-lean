import DiskDet.StripMovingPair

/-! Measurability of the whole one-parameter action on uncut disk fields and boundary lengths. -/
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

open scoped ComplexConjugate

theorem dilation_at {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Continuous (fun b => (dilation b).act z) := by
  have h : Continuous (fun b => (dilation b).a) := by
    change Continuous (fun b => (apex 0 (exp b) - Complex.I) / conj (apex 0 (exp b) + Complex.I))
    apply Continuous.div
    · unfold apex
      fun_prop
    · unfold apex
      fun_prop
    intro b
    exact (map_ne_zero _).mpr (Semicircle.den (by rw [apex_im]; exact (exp_pos b).le))
  simp only [Sobolev.Chart.act,HarmonicKernel.automorphism,unit_rotation,one_mul]
  exact (continuous_const.sub h).div
    (continuous_const.sub ((continuous_star.comp h).mul continuous_const))
    (fun b => (dilation b).denom hz)

theorem image_cont (t : Triple) : Continuous (image t) := by
  have he : (fun b => (image t b).val) = fun b =>
      ((dilation b).act (pole t),(dilation b).act (MobiusChart.second t),
        (dilation b).act (third t)) := by
    funext b
    obtain ⟨h₁,h₂,h₃⟩ := normalize_marks t (image t b)
    rw [← image_eq t b (z := MobiusChart.pole t) t.property.1.le,← image_eq t b (z := MobiusChart.second t) t.property.2.1.le,
      ← image_eq t b (z := MobiusChart.third t) t.property.2.2.1.le,h₁,h₂,h₃]
    rfl
  apply continuous_induced_rng.mpr
  change Continuous (fun b => (image t b).val)
  rw [he]
  exact (dilation_at t.property.1.le).prodMk ((dilation_at t.property.2.1.le).prodMk
    (dilation_at t.property.2.2.1.le))


def shiftDisk (a : ℝ) (t : Triple) (b : ℝ) (x : Pair) : Pair :=
  (pull (image t b) t x.1 + boundaryCharge a • localCode (logField t (image t b)),
    push (image t b) t x.2)

theorem joint_meas (a : ℝ) (t : Triple) :
    Measurable (fun z : Pair × ℝ => shiftDisk a t z.2 z.1) := by
  have hg : Measurable (fun z : Pair × ℝ => image t z.2) :=
    (image_cont t).measurable.comp measurable_snd
  have hf := (pull_meas t).comp (measurable_fst.fst.prodMk hg)
  have hl := (measurable_localCode.comp
    (coordinates_meas (logField_read_meas t))).comp hg
  exact (hf.add ((measurable_const (a := boundaryCharge a)).smul hl)).prodMk
    (push_cont ((image_cont t).comp continuous_snd) continuous_const continuous_fst.snd).measurable

theorem shift_meas (a : ℝ) (t : Triple) (b : ℝ) : Measurable (shiftDisk a t b) :=
  (((pull (image t b) t).continuous.measurable.comp measurable_fst).add
    measurable_const).prodMk
      (push_cont continuous_const continuous_const continuous_snd).measurable

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
