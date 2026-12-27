import DiskDet.StripMovingSize

/-! Cancellation of the additive constant and the deterministic two-pole offset. -/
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

def calibration (a : ℝ) := criticalScale a * Semicircle.stretch a 0

theorem calibration_pos (h : a < 2) : 0 < calibration a :=
  mul_pos (criticalScale_pos h) (stretch_pos a 0)

theorem scale_eq (a : ℝ) :
    scale a = Palm.stretch a (a * log 2) * (calibration a : ℝ≥0∞) := by
  rw [scale,poleConstant,poleScale,calibration,ENNReal.coe_mul,offset,Palm.stretch,
    mul_zero,exp_zero,ENNReal.ofReal_one,mul_one,show a/2*(a*log 2) = a^2/2 * log 2 by ring]
  ac_rfl

theorem size_shift {p : V × ℝ} (hp : Good ha p.1) :
    p.2 + a * log 2 - level a (size ha p) =
      Palm.shift a (markedMass ha.1 ha.2 p.1) 1 - 2/a * log (calibration a) := by
  let m := sub_inserted ha.1 ha.2 p.1 univ
  have hm : 0 < m := hp.2.1
  have ht : m ≠ ∞ := hp.2.2.1
  have hk := ENNReal.coe_pos.mpr (calibration_pos ha.2)
  have hv := positive_product hk hm
  have hw : (calibration a : ℝ≥0∞) * m ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ht
  have he : size ha p = Palm.stretch a p.2 * (Palm.stretch a (a * log 2) *
      ((calibration a : ℝ≥0∞) * m)) := by
    unfold size m
    rw [scale_eq]
    ac_rfl
  rw [he,level_scale ha.1 (positive_product (show 0 < Palm.stretch a (a * log 2) from ENNReal.ofReal_pos.mpr (exp_pos _)) hv)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw),level_scale ha.1 hv hw,
    level,ENNReal.toReal_mul,ENNReal.coe_toReal,
    log_mul (NNReal.coe_pos.mpr (calibration_pos ha.2)).ne' (ENNReal.toReal_pos hm.ne' ht).ne',
    Palm.shift,one_div,log_inv]
  change _ = 2/a * -log m.toReal - _
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
