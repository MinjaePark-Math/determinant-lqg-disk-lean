import DiskDet.StripPoleDisintegration
import DiskDet.StripAssembled

/-! The same reconstruction map applied to the negative radial norm gives the projected model pointwise. -/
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


def normPath (d : ℝ) (w : Trajectory) : Motion where
  toFun := radialValue d w
  continuous_toFun := by
    have h := Radius.radial_cont.comp (show Continuous (fun t : ℝ => ((d,w),t)) from continuous_const.prodMk continuous_id)
    exact h

theorem norm_meas (d : ℝ) : Measurable (normPath d) := by
  apply eval_embed.measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro i
  have h := Radius.radial_cont.measurable.comp
    (show Measurable (fun w : Trajectory => ((d,w),(i:ℝ))) by fun_prop)
  exact h

def snapshot (a : ℝ) (D : Source) (ω : Ω) : Data :=
  ((projection A).Y ω,fun k => ⟨((projection A).lateral a D).part k ω,
    ((projection A).lateral a D).finite k ω⟩)

theorem snapshot_meas (a : ℝ) (D : Source) : Measurable (snapshot A a D) :=
  (projection A).Y_meas.prodMk (measurable_pi_lambda _ fun k =>
    (((projection A).lateral a D).part k).measurable.subtype_mk)

theorem height_norm (a : ℝ) (w : Trajectory) :
    height a (normPath (drift a) w) = body a w := by
  apply dual_ext
  intro f
  rw [height_read,body_test]
  rfl

theorem piece_norm (a : ℝ) (D : Source) (k : ℕ) (ω : Ω) (w : Trajectory) :
    piece a k (snapshot A a D ω,normPath (drift a) w) =
      (paths.bands ((projection A).lateral a D) a).piece a k (ω,w) := by
  let l := (projection A).lateral a D
  have hh : ∀ᵐ u ∂l.part k ω, side k u :=
    ((projection A).equivalent a D ω k).1.ae_le (ae_restrict_mem (side_meas k))
  change (l.part k ω).withDensity (fun u => density a k (normPath (drift a) w,u)) =
    (l.part k ω).withDensity (fun u => (paths.bands l a).density a k (w,u))
  apply withDensity_congr_ae
  filter_upwards [hh] with u hu
  rw [radial_eq _ _ _ hu,density,stopped_eq hu]
  rfl

theorem length_norm (a : ℝ) (D : Source) (ω : Ω) (w : Trajectory) :
    length a (snapshot A a D ω,normPath (drift a) w) =
      (paths.bands ((projection A).lateral a D) a).tail a 0 (ω,w) :=
  Measure.sum_congr (fun k => piece_norm A a D k ω w)

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
