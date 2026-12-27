import DiskDet.StripHalfBands

/-! Unmarked and re-marked convergence for the common-path construction. -/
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

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

namespace Fixed
open DiameterGreen.Grid
variable {A : SmoothBasis} {c : ℕ → ℝ}

theorem Stationary.coupling (h : Stationary A c) :
    Bands.Coupling freeSource (driver A) h.local_control.choose c
      (fun n => paths.bands ((projection A).lateral (c n) (low (h.subcritical n))) (c n))
      (paths.bands ((projection A).lateral 2 high) 2)
      (fun n => original (projection A).Y id (c n)) (original (projection A).Y id 2) :=
  h.local_control.choose_spec.couple (projection A).Y_meas

theorem Stationary.disk_limit (h : Stationary A c) :
    Tendsto (fun n => disk (h.coupling.admissible n)) atTop
      (𝓝 (disk (valid_two (records_positive h.coupling.endpoint_positive)))) :=
  h.coupling.original_chart

theorem Stationary.selected_limit (h : Stationary A c) :
    Tendsto (fun n => representative target (weyl_meas target) (c n)
        (disk (h.coupling.admissible n))) atTop
      (𝓝 (representative target (weyl_meas target) 2
        (disk (valid_two (records_positive h.coupling.endpoint_positive))))) :=
  h.coupling.selected_limit ((projection A).endpoint.mono fun _ hx => hx.2)


end Fixed
end Radius
end DiskDet.TripleAction.Strip
