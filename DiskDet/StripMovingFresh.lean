import DiskDet.StripMovingExistence

/-! Sampling fresh marks after an arbitrary deterministic change of chart. -/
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

local notation "Cht" => NearCritical.Chart
open Rechart

def change (a : ℝ) (t g : Triple) (x : Cht) : Cht :=
  applyChart t (params a,x,g)

theorem change_cont (a : ℝ) (t : Triple) (x : Cht) :
    Continuous (fun g => change a t g x) :=
  (continuous_apply t).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem change_length (a : ℝ) (t g : Triple) (x : Cht) :
    Rechart.lengthOf (change a t g x) = push g t (Rechart.lengthOf x) :=
  unit_push g t x.2

theorem cancel_push (t g r : Triple) (ν : Perimeter) :
    push (pre t r g) t (push g t ν) = push r t ν := by
  rw [← push_chain (pre t r g) r t, push_factor r t g,push_chain,push_chain,push_id]

theorem change_again (h : 0 < a) (t g r : Triple) (x : Cht) :
    change a t (pre t r g) (change a t g x) = change a t r x := by
  have hq : boundaryCharge a ≠ 0 := (charge_positive h).ne'
  apply Prod.ext
  · change boundaryCharge a • weyl t ((1 / boundaryCharge a) •
      (boundaryCharge a • weyl t ((1 / boundaryCharge a) • x.1,g)),pre t r g) = _
    rw [one_div,inv_smul_smul₀ hq,weyl_action,pre,act_inv,← one_div]
    rfl
  · change (finite (push (pre t r g) t (Rechart.lengthOf (change a t g x)))).normalize = _
    rw [change_length,cancel_push]
    rfl

def resample (a : ℝ) (t : Triple) (F : Cht → ℝ≥0∞) (x : Cht) :=
  ∫⁻ w, F (change a t (cyclic t w) x) ∂iid (Rechart.lengthOf x)

theorem resample_meas (a : ℝ) (t : Triple) {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    Measurable (resample a t F) :=
  (hf.comp (unitImage_meas t (weyl_meas t) a)).lintegral_kernel_prod_right' (κ := unitDraws)

theorem resample_invariant (h : 0 < a) (t g : Triple) (x : Cht)
    [NoAtoms x.2.toMeasure] {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    resample a t F (change a t g x) = resample a t F x := by
  have hm : Measurable (fun r => F (change a t r (change a t g x))) :=
    hf.comp (change_cont _ _ _).measurable
  haveI : NoAtoms (finite (Rechart.lengthOf x)).toMeasure := ‹NoAtoms x.2.toMeasure›
  rw [resample,change_length,TripleAction.sampling t g (length_ne x) hm]
  simp only [change_again h,resample]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
