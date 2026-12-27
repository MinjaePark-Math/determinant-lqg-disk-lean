import DiskDet.StripMovingPlaced

/-! The independent Gaussian part under the transported record. -/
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

def targetTest (F : Cht → ℝ≥0∞) (x : V) :=
  ∫⁻ u, F (ExtraField.add 1 (calibrated ha x,u)) ∂(gaussianLaw A.e).toMeasure

theorem calibrated_meas : Measurable (calibrated ha) :=
  (centerShift_cont a (calibration a)).measurable.comp (Palm.unitChart_meas ha.1 ha.2)

theorem targetTest_meas {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    Measurable (targetTest A ha F) :=
  ((hf.comp (ExtraField.add_meas 1)).comp
    ((calibrated_meas ha).prodMap (measurable_id (α := H0)))).lintegral_prod_right'

theorem rotate_test (g : Triple) {v : Record} {F : Cht → ℝ≥0∞} (hf : Measurable F) :
    testBulk A a (viewUnit a F) v =
      ∫⁻ u, F (normalized a (seen a ((onDensity (backChart g) target).adjoint u) v))
        ∂(gaussianLaw A.e).toMeasure := by
  have hr : MeasurePreserving (Readout.field id (bulk A.e)) Pstd (gaussianLaw A.e).toMeasure := by
    refine ⟨Readout.measurable_field _ _,?_⟩
    change (Pstd).map _ = (SequenceLaw.source 1).map _
    rw [TwoCharge.standard_source]
  have hm : Measurable (fun u => seen a u v) :=
    (measurable_localCode.add measurable_const).prodMk measurable_const
  have hv : Measurable (fun u => viewUnit a F (seen a u v)) :=
    (viewUnit_meas a hf).comp hm
  exact (hr.lintegral_comp hv).trans ((gff_preserving (backChart g) target A A).lintegral_comp hv).symm

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
