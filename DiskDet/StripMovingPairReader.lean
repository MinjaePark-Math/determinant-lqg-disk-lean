import DiskDet.StripMovingGeometry
import DiskDet.StripMovingWindows

/-! Recovering the two-pole disk from the same record that accepts the third insertion. -/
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

def scale (a : ℝ) := poleConstant a 0

theorem scale_good (ha' : a < 2) : 0 < scale a ∧ scale a ≠ ∞ :=
  ⟨(poleConstant_good 0 ha').1,(poleConstant_good 0 ha').2.ne⟩

theorem scale_mul (a d : ℝ) : scale a * Palm.stretch a d = poleConstant a d := by
  simp only [scale,poleConstant,poleScale,Palm.stretch,mul_zero,exp_zero,ENNReal.ofReal_one,mul_one]
  ac_rfl

def stripOut (a : ℝ) (v : V) (i : ℕ) :=
  v i - a * (Radius.jac (Palm.rays i) - log 2)

theorem stripOut_meas (a : ℝ) : Measurable (stripOut a) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub measurable_const

theorem stripOut_paired (x : V) (d : ℝ) :
    stripOut a (paired ha (x,d)).1 = fun i => Palm.observe x i + d := by
  funext i
  let z := Palm.rays i
  change Palm.observe x i + a/2 * HarmonicKernel.K z (ray 1 right) + a/2 * HarmonicKernel.K z (ray 1 left) +
    d - a * (Radius.jac z - log 2) = _
  rw [Palm.boundary_K,Palm.boundary_K,Radius.jac]
  change _ + a/2 * (-2 * log ‖z-1‖) + a/2 * (-2 * log ‖z-(-1)‖) + _ - _ = _
  rw [sub_neg_eq_add,add_comm z (1:ℂ),norm_sub_rev z (1:ℂ)]
  ring

def localPair (a : ℝ) (v : V) :=
  localCode (Palm.toH (stripOut a v)) + a • J

def localLength (a : ℝ) (μ : Measure U) := scale a • μ.map rim.symm

def decoded (a : ℝ) (y : V) (p : Record) : Pair :=
  (localCode (Readout.field id (bulk A.e) y) + localPair a p.1,clip (localLength a p.2))

theorem decoded_meas (a : ℝ) : Measurable (Function.uncurry (decoded A a)) := by
  have hm : Measurable (localLength a) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [localLength,Measure.smul_apply,smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp
      (Measure.measurable_map _ rim.symm.continuous.measurable))
  have hv : Measurable (localPair a) :=
    (measurable_localCode.comp (Palm.toH_meas.comp (stripOut_meas a))).add measurable_const
  exact (((measurable_localCode.comp (Readout.measurable_field id (bulk A.e))).comp
    measurable_fst).add (hv.comp measurable_snd.fst)).prodMk
    (clip_meas.comp (hm.comp measurable_snd.snd))

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
