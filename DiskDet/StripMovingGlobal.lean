import DiskDet.StripMovingEndpoint
import DiskDet.SpectralNormalization

/-! The global harmonic distribution underlying the chart of the original disk. -/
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

open Sobolev.Change
variable (h : a ∈ Ioc (0:ℝ) 2)

theorem scaled_harmonic {L : ℝ} (hl : 0 < L) :
    (scaled (adjustedFamily A h) a L.toNNReal).toMeasure.map Palm.localPair =
    (atLength a L (harmonicFamily A h)).toMeasure := by
  have hv := Palm.localPair_meas.comp (background_continuous a L.toNNReal).measurable
  rw [scaled,ProbabilityMeasure.toMeasure_map,atLength_eval,
    Measure.map_map Palm.localPair_meas (background_continuous _ _).measurable,
    adjustedFamily,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hv (Semicircle.adjust_meas a),globalFamily,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (hv.comp (Semicircle.adjust_meas a)) recoverChart_meas,
    harmonicFamily,centered,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (put_meas a L) (centerShift_cont _ _).measurable]
  apply Measure.map_congr
  filter_upwards [recover_chart A h] with x hx
  apply Prod.ext
  · simp only [Function.comp_apply,Palm.localPair,background,Semicircle.adjust,map_smul,map_add,map_sub,
      Real.coe_toNNReal _ hl.le,hx,putLength,coefficients,centerShift,Semicircle.stretch,
      exp_zero,mul_one,NNReal.coe_mk]
  · rfl

theorem adjusted_local (p : ℝ) {L : ℝ} (hl : 0 < L) :
    (qDisk A (adjustedFamily A h) p a L.toNNReal).toMeasure.map Palm.localPair =
    fullAt A p a L (harmonicFamily A h) := by
  let σ := (scaled (adjustedFamily A h) a L.toNNReal).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  have he : (σ.map Palm.localPair).prod G = (σ.prod G).map (Prod.map Palm.localPair id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map σ G Palm.localPair_meas measurable_id
  rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map Palm.localPair_meas (continuous_addGaussian _).measurable,
    fullAt,← scaled_harmonic A h hl,he,Measure.map_map (addBulk_meas p)
      (Palm.localPair_meas.prodMap measurable_id)]
  congr 1
  funext z
  simp only [Function.comp_apply,Palm.localPair,addGaussian,addBulk,map_add,map_smul]
  rfl

theorem ordinary_at_length {L : ℝ} (hl : 0 < L) :
    (atLength a L (threePoint A h)).toMeasure =
    (qDisk A (adjustedFamily A h) (boundaryCharge a) a L.toNNReal).toMeasure.map Palm.localPair := by
  rw [disk_split A h,combined_at_length,adjusted_local A h _ hl]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
