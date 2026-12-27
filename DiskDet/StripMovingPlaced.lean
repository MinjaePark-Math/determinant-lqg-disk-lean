import DiskDet.StripMovingScale

/-! Reading the transported mass and probability perimeter after cancellation of scale. -/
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

def calibrated (x : V) := centerShift a (calibration a) (radiant ha x)

def seen (a : ℝ) (u : H0) (v : Record) : Pair :=
  (localCode u + localPair a v.1,clip (localLength a v.2))

def backChart (g : Triple) := pre target target g

theorem chart_length (g : Triple) (x : V) :
    push target g (Rechart.lengthOf (radiant ha x)) =
    asPerimeter (change a target (backChart g) (calibrated ha x)).2 := by
  change _ = Rechart.lengthOf (change a target (backChart g) (calibrated ha x))
  rw [change_length,backChart,push_factor,push_id]
  rfl

theorem placed_measure (g : Triple) {p : V × ℝ} (hp : Good ha p.1) (v : H0) :
    finite (seen a v (mappedRecord ha g p)).2 =
      (size ha p).toNNReal • (change a target (backChart g) (calibrated ha p.1)).2.toFiniteMeasure := by
  rw [seen,size_length ha g hp,chart_length ha]
  rfl

theorem placed_unit (g : Triple) {p : V × ℝ} (hp : Good ha p.1) (v : H0) :
    (normalized a (seen a v (mappedRecord ha g p))).2 =
      (change a target (backChart g) (calibrated ha p.1)).2 := by
  change (finite (seen a v (mappedRecord ha g p)).2).normalize = _
  rw [placed_measure ha g hp,scaled_unit _ (ENNReal.toNNReal_pos
    (size_good ha hp).1.ne' (size_good ha hp).2)]

theorem placed_shift (g : Triple) {p : V × ℝ} (hp : Good ha p.1) (v : H0) :
    (normalized a (seen a v (mappedRecord ha g p))).1 =
      localCode v + localPair a (Palm.view a g p) - level a (size ha p) • localCode oneImage := by
  change _ - (2/a * log ((finite (seen a v (mappedRecord ha g p)).2).mass:ℝ)) •
    localCode oneImage = _
  rw [placed_measure ha g hp,scaled_mass]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
