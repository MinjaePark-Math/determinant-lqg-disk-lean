import DiskDet.StripChangePin

/-! Joint field and boundary length before the maximum is shifted. -/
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
open Semicircle Real DiameterGreen.Grid DiameterGreen
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

def freePair (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :=
  (freeStrip A a z,(projection A).freeLength ha z.2 z.1)

def polePair (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :=
  (twoPoles A a z,twoLength ha z)

theorem polePair_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (polePair A ha) :=
  (twoPoles_meas A a).prodMk (twoLength_meas ha)

theorem pair_transport (ha : a ∈ Ioo (0:ℝ) 2) :
    freePair A ha =ᵐ[infinite a] (polePair A ha ∘ changePin A a) := by
  filter_upwards [change_field A a,first_ae a (change_length A ha)] with z h k
  exact Prod.ext h (k z.2)

theorem freePair_ae (ha : a ∈ Ioo (0:ℝ) 2) :
    AEMeasurable (freePair A ha) (infinite a) :=
  ((polePair_meas A ha).comp (changePin_meas A a)).aemeasurable.congr (pair_transport A ha).symm

theorem joint_pole_law (ha : a ∈ Ioo (0:ℝ) 2) :
    (infinite a).map (freePair A ha) = (infinite a).map (polePair A ha) := by
  rw [Measure.map_congr (pair_transport A ha),← Measure.map_map (polePair_meas A ha)
    (changePin_meas A a),(changePin_law A ha).map_eq]

def readLength (ha : a ∈ Ioo (0:ℝ) 2) := twoLength ha ∘ decodePoles A a

theorem readLength_meas (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (readLength A ha) := (twoLength_meas ha).comp (decodePoles_meas A a)

theorem read_freeLength (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ z ∂infinite a, readLength A ha (freeStrip A a z) =
      (projection A).freeLength ha z.2 z.1 := by
  filter_upwards [decode_free A a,first_ae a (change_length A ha)] with z h k
  exact (congrArg (twoLength ha) h).trans (k z.2).symm

end Fixed
end Radius
end DiskDet.TripleAction.Strip
