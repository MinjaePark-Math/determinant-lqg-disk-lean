import DiskDet.StripMovingIdentification

/-! Ordinary unit perimeter, with the near-critical scale removed before biasing. -/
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

open Palm.MarkLimit.Block

theorem center_twice (a : ℝ) {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v)
    (ν : ProbabilityMeasure Cht) :
    centered a u (centered a v ν) = centered a (u*v) ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [centered,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (centerShift_cont _ _).measurable (centerShift_cont _ _).measurable]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,centerShift,NNReal.coe_mul,
    Real.log_mul (NNReal.coe_pos.mpr hu).ne' (NNReal.coe_pos.mpr hv).ne',mul_add,add_smul]
  abel

def ordinary (ha : a ∈ Ioo (0:ℝ) 2) :=
  disk ((Moving.valid A ha).rescale (inv_pos.mpr (criticalScale_pos ha.2)))

theorem ordinary_eq :
    ordinary A ha = centered a (criticalScale a)⁻¹ (fullDisk A ha) :=
  disk_rescale (Moving.valid A ha) (inv_pos.mpr (criticalScale_pos ha.2))

theorem ordinary_chart :
    representative target (weyl_meas target) a (ordinary A ha) =
      combined A localCode (centered a (Semicircle.stretch a 0) (Palm.radialChart ha.1 ha.2)) := by
  rw [ordinary_eq,rechart_shift target ha.1,marked_identification A ha,combine_shift,
    center_twice _ (inv_pos.mpr (criticalScale_pos ha.2)) (calibration_pos ha.2),
    calibration,inv_mul_cancel_left₀ (criticalScale_pos ha.2).ne']

theorem ordinary_rescaled :
    centered a (criticalScale a) (ordinary A ha) = fullDisk A ha := by
  rw [ordinary_eq,center_twice _ (criticalScale_pos ha.2) (inv_pos.mpr (criticalScale_pos ha.2)),
    mul_inv_cancel₀ (criticalScale_pos ha.2).ne']
  apply ProbabilityMeasure.toMeasure_injective
  rw [centered,ProbabilityMeasure.toMeasure_map,show centerShift a 1 = id by
    funext z; simp [centerShift],Measure.map_id]

theorem near_chart :
    representative target (weyl_meas target) a (fullDisk A ha) =
      centered a (Semicircle.stretch a 0) (combined A localCode (Palm.nearChart ha.1 ha.2)) := by
  rw [marked_identification A ha,combine_shift,Palm.nearChart,
    center_twice _ (stretch_pos _ _) (criticalScale_pos ha.2),mul_comm,calibration]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
