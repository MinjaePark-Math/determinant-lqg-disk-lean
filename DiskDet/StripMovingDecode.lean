import DiskDet.StripMovingAllMass

/-! Decoding the insertion measure at a fixed triple, including triples in a Haar-null slice. -/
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

def eraseMarks (a : ℝ) (g : Triple) (v : V) : V := fun i => v i - Palm.pot a g (Palm.rays i)

def readMarks (g : Triple) (v : V) : Measure U :=
  (Palm.lengthOf ha.1 ha.2 (eraseMarks a g v)).withDensity (Palm.insertWeight a g)

theorem readMarks_meas (g : Triple) : Measurable (readMarks ha g) := by
  have hm : Measurable (eraseMarks a g) := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).sub measurable_const
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [readMarks,withDensity_apply _ hs,← lintegral_indicator hs]
  exact (Measure.measurable_lintegral ((Palm.weight_meas a g).indicator hs)).comp
    ((Palm.lengthOf_meas ha.1 ha.2).comp hm)

theorem cancel_marks (a : ℝ) (g : Triple) (v : V) :
    eraseMarks a g (Palm.insertSeq a g Palm.rays v) = v := by
  funext i
  exact add_sub_cancel_right _ _

theorem readMarks_direct (g : Triple) : ∀ᵐ x ∂Pstd, ∀ d : ℝ,
    readMarks ha g (Palm.readings a g Palm.rays (x,d)) =
      Palm.stretch a d • (Palm.insertedAt ha.1 ha.2 g x).2 := by
  filter_upwards [Palm.lengthOf_exact ha.1 ha.2] with x hx d
  rw [readMarks,Palm.readings,Function.comp_apply,cancel_marks]
  have hd := hx d
  change Palm.lengthOf ha.1 ha.2 (Palm.plain Palm.rays (x,d)) =
    Palm.stretch a d • (sub_limit ha.1 ha.2 x).toMeasure at hd
  rw [hd,withDensity_smul_measure,
    Palm.insertedAt,Palm.product_density]
  rfl

theorem readMarks_carried (g : Triple) : ∀ᵐ x ∂Pstd, ∀ d : ℝ,
    readMarks ha g (Palm.view a g (x,d)) =
      Palm.stretch a d • (sub_inserted ha.1 ha.2 x).map (TripleAction.edge target g) := by
  filter_upwards [Palm.smooth_correction ha.1 ha.2 g,Palm.with_correction ha.1 ha.2 g]
    with x he hc d
  rw [readMarks,Palm.view,Palm.carried_decomp a g target Palm.rays_lt]
  simp only [Function.comp_apply,cancel_marks,he d,hc d]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
