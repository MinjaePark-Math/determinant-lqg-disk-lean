import DiskDet.StripTiltTransport

/-! Simultaneous shift of the jointly measurable lateral regularization. -/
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
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

theorem move_difference (u : ℝ) (hr : 0 < r) :
    ∀ᵐ ω ∂L.law u, ∀ᵐ x : ℝ ∂volume, fieldDiff A r (L.move u ω,x) =
      fieldDiff A r (ω,x) - u * L.response r x := by
  apply (Measure.ae_ae_comm (p := fun x ω =>
      fieldDiff A r (L.move u ω,x) = fieldDiff A r (ω,x) - u * L.response r x)
    (measurableSet_eq_fun ((fieldDiff_meas A hr).comp
      (((L.move_meas u).comp measurable_snd).prodMk measurable_fst))
      (((fieldDiff_meas A hr).comp measurable_swap).sub
        (measurable_const.mul ((L.response_meas hr).comp measurable_fst))))).mp
  filter_upwards [line_regular] with x hx
  have h₀ := fieldDiff_ae A hr hx.1
  filter_upwards [(L.ac u).ae_le h₀,(L.move_preserving u).quasiMeasurePreserving.ae h₀,
    L.move_eval u (diff_meas A x r) (diff_linear A hx.1 hr)] with ω h k g
  change fieldDiff A r (ω,x) = _ at h
  change fieldDiff A r (L.move u ω,x) = _ at k
  rw [h,k,g,L.response_eq hx.1 hr]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
