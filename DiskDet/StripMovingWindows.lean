import DiskDet.StripMovingWindowTest

/-! The strip orbit tested on the two unit windows. -/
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
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

def average (ha : a ∈ Ioo (0:ℝ) 2) (F : Pair → ℝ≥0∞) :=
  ∫⁻ x, ENNReal.ofReal (Strip.weight a (record x)) * F x ∂(assembled A a (low ha)).toMeasure

theorem nested_meas {X : Type} [MeasurableSpace X] (j v : ℝ → X → X)
    (hj : Measurable (fun p : X × ℝ => j p.2 p.1))
    (hv : Measurable (fun p : X × ℝ => v p.2 p.1))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun z : X × (ℝ × ℝ) => f (j z.2.2 (v z.2.1 z.1))) := by
  have he : Measurable (fun z : X × (ℝ × ℝ) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact (hf.comp hj).comp ((hv.comp he).prodMk measurable_snd.snd)

theorem windows (F : Pair → ℝ≥0∞) (hf : Measurable F)
    (hs : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure, Stable a F x) :
    (∫⁻ z, windowTest a F (truncate (polePair A ha z)) ∂infinite a) =
      peakMass A ha * average A ha F := by
  let P := (assembled A a (low ha)).toMeasure
  let R := constantMeasure (drift a)
  let S := (volume : Measure ℝ)
  let H := fun v : Pair × (ℝ × ℝ) =>
    windowTest a F (shiftDisk a target v.2.2 (verticalDisk a v.2.1 v.1))
  have hh : Measurable H := nested_meas (shiftDisk a target) (verticalDisk a)
    (Moving.joint_meas a target) (vertical_meas a) (windowTest_meas a hf)
  have hv : (∫⁻ x, ∫⁻ p, H (x,p) ∂R.prod S ∂P) = ∫⁻ p, ∫⁻ x, H (x,p) ∂P ∂R.prod S :=
    lintegral_lintegral_swap (f := fun x p => H (x,p)) hh.aemeasurable
  rw [lintegral_prod_symm _ hh.lintegral_prod_left'.aemeasurable] at hv
  rw [whole_orbit A ha target (windowTest_meas a hf)]
  refine congrArg (peakMass A ha * ·) (hv.symm.trans ?_)
  apply lintegral_congr_ae
  filter_upwards [hs,nonzero A ha,regular_perimeter A ha] with x h hx hr
  have he : Measurable (fun p => H (x,p)) := hh.comp measurable_prodMk_left
  rw [lintegral_prod _ he.aemeasurable]
  exact inside ha.1 h hx hr

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
