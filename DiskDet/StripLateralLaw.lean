import DiskDet.StripJointRadial

/-! Retain the lateral field and the actual finite measures on all bands in the disintegration. -/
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


abbrev Part := {μ : Measure B // IsFiniteMeasure μ}
abbrev Data := LocalDual × (ℕ → Part)

def lateral (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) : Data :=
  ((projection A).Y ω,fun k => ⟨((projection A).lateral a (low ha)).part k ω,
    ((projection A).lateral a (low ha)).finite k ω⟩)

theorem lateral_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (lateral A ha) :=
  (projection A).Y_meas.prodMk (measurable_pi_lambda _ fun k =>
    (((projection A).lateral a (low ha)).part k).measurable.subtype_mk)

theorem lateral_indep (ha : a ∈ Ioo (0:ℝ) 2) : IndepFun (path A) (lateral A ha) freeSource := by
  apply Direction.independent_path (lateral_meas A ha)
  intro J c u
  let K := Direction.combo (Direction.readings A J) c
  apply K.of_move (lateral_meas A ha)
  filter_upwards [Direction.move_joint_field A J c u,K.move_bands u ha] with ω h k
  exact Prod.ext h (funext fun i => Subtype.ext (congrFun k i))

def source (k : ℕ) : Kernel Data B :=
  ⟨fun y => (y.2 k).val,measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)⟩

instance source_sf (k : ℕ) : IsSFiniteKernel (source k) :=
  pointwise_sf _ fun x => (x.2 k).property

def density (a : ℝ) (k : ℕ) (p : Motion × B) :=
  ENNReal.ofReal (exp (a/2 * p.1 (stopped k p.2)))

theorem density_meas (a : ℝ) (k : ℕ) : Measurable (density a k) :=
  (measurable_const.mul ((show Continuous (fun p : Motion × B => p.1 (stopped k p.2))
    from continuous_fst.eval ((stopped_cont k).comp continuous_snd)).measurable)).exp.ennreal_ofReal

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
