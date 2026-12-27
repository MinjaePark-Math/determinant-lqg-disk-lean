import DiskDet.StripRebuildNorm

/-! One reconstruction map for the projected law and for the law seen at the maximum. -/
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


def output (a : ℝ) (x : Data × Motion) : Pair := (field a x,clip (length a x))

theorem output_meas (a : ℝ) : Measurable (output a) :=
  (field_meas a).prodMk (clip_meas.comp (length_meas a))

def normLaw (a : ℝ) : Measure Motion := (driver A).map (normPath (drift a))

instance norm_probability (a : ℝ) : IsProbabilityMeasure (normLaw A a) :=
  Measure.isProbabilityMeasure_map (norm_meas _).aemeasurable

theorem output_norm (a : ℝ) (D : Source) (ω : Ω) (w : Trajectory) :
    output a (snapshot A a D ω,normPath (drift a) w) =
      (original (projection A).Y id a (ω,w),
        (paths.bands ((projection A).lateral a D) a).total a (ω,w)) := by
  rw [output,field,height_norm,length_norm]
  rfl

theorem assembled_law (a : ℝ) (D : Source) :
    (assembled A a D).toMeasure =
      ((freeSource.map (snapshot A a D)).prod (normLaw A a)).map (output a) := by
  rw [normLaw,Measure.map_prod_map _ _ (snapshot_meas A a D) (norm_meas _),
    Measure.map_map (output_meas a) ((snapshot_meas A a D).prodMap (norm_meas _)),
    assembled,Bands.joint,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.coe_mk]
  exact Measure.map_congr (ae_of_all _ fun x => (output_norm A a D x.1 x.2).symm)

theorem assembled_of_centered (ha : a ∈ Ioo (0:ℝ) 2)
    (hc : (centeredLaw A ha).toMeasure = normLaw A a) :
    (assembled A a (low ha)).toMeasure =
      ((freeSource.map (lateral A ha)).prod (centeredLaw A ha).toMeasure).map (output a) := by
  rw [hc,assembled_law]
  rfl

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
