import DiskDet.StripMovingTargetTest
import DiskDet.StripMovingPlacedField

/-! Integrating the normalized target, with the semicircle convention and the independent bulk. -/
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

def targetLaw (ha : a ∈ Ioo (0:ℝ) 2) :=
  ExtraField.noise A 1 (centered a (calibration a) (Palm.radialChart ha.1 ha.2))

theorem calibrated_law : (centered a (calibration a) (Palm.radialChart ha.1 ha.2)).toMeasure =
    (sub_tilt ha.1 ha.2).map (calibrated ha) := by
  rw [centered,ProbabilityMeasure.toMeasure_map,Palm.radialChart,ProbabilityMeasure.coe_mk,
    Measure.map_map (centerShift_cont _ _).measurable (Palm.unitChart_meas ha.1 ha.2)]
  rfl

theorem target_integral {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂(targetLaw A ha).toMeasure) =
    ∫⁻ x, targetTest A ha F x ∂sub_tilt ha.1 ha.2 := by
  have hh : Measurable (fun v : Cht × H0 => F (ExtraField.add 1 v)) :=
    hf.comp (ExtraField.add_meas 1)
  rw [targetLaw,ExtraField.noise,ProbabilityMeasure.toMeasure_map,lintegral_map hf
    (ExtraField.add_meas 1),ProbabilityMeasure.toMeasure_prod,lintegral_prod _ hh.aemeasurable,
    calibrated_law ha,lintegral_map hh.lintegral_prod_right' (calibrated_meas ha)]
  rfl

theorem target_invariant (g : Triple) {p : V × ℝ} (hp : Good ha p.1)
    (hv : stripOut a (Palm.view a g p) ∈ admissibleReads)
    {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    testBulk A a (viewUnit a (resample a target F)) (mappedRecord ha g p) =
      targetTest A ha (resample a target F) p.1 := by
  rw [rotate_test A g (resample_meas a target hf)]
  apply lintegral_congr
  intro u
  rw [placed_field ha g hp hv]
  haveI : NoAtoms (ExtraField.add 1 (calibrated ha p.1,u)).2.toMeasure := hp.2.2.2.2
  exact resample_invariant ha.1 _ _ _ hf

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
