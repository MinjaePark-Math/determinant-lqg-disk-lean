import DiskDet.StripMovingOrdinary

/-! Passage of the deterministic semicircle correction through the critical limit. -/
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

def shiftAmount (a : ℝ) := 2/a * log (Semicircle.lengthFactor a)

def subtractAmount (p : ℝ × Cht) : Cht :=
  (p.2.1 - p.1 • localCode oneImage,p.2.2)

theorem subtract_cont : Continuous subtractAmount :=
  (continuous_snd.fst.sub (continuous_fst.smul continuous_const)).prodMk continuous_snd.snd

theorem amount_cont : ContinuousAt shiftAmount 2 := by
  have h : Continuous Semicircle.lengthFactor := by unfold Semicircle.lengthFactor; fun_prop
  exact (continuousAt_const.div continuousAt_id (by norm_num : (2:ℝ) ≠ 0)).mul
    (h.continuousAt.log (lengthFactor_pos 2).ne')

theorem shift_map (a : ℝ) (ν : ProbabilityMeasure Cht) :
    centered a (Semicircle.stretch a 0) ν =
      ((diracProba (shiftAmount a)).prod ν).map subtract_cont.measurable.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [centered,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
    Measure.map_map subtract_cont.measurable measurable_prodMk_left]
  congr 1
  funext z
  simp [Function.comp_apply,subtractAmount,shiftAmount,centerShift,Semicircle.stretch]

theorem shift_limit {c : ℕ → ℝ} {P : ℕ → ProbabilityMeasure Cht} {ν : ProbabilityMeasure Cht}
    (ht : Tendsto c atTop (𝓝 2)) (hp : Tendsto P atTop (𝓝 ν)) :
    Tendsto (fun i => centered (c i) (Semicircle.stretch (c i) 0) (P i))
      atTop (𝓝 (centered 2 (Semicircle.stretch 2 0) ν)) := by
  simp_rw [shift_map]
  apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ subtract_cont
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp (amount_cont.tendsto.comp ht)).prodMk_nhds hp)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
