import DiskDet.StripCombineMove
import DiskDet.StripMoveField
import DiskDet.StripMoveCritical

/-! Independence of the entire lateral field, together with all the critical and subcritical band measures, from the continuous radial path. -/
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

variable {ι : Type*} [Countable ι] {c : ι → ℝ}

theorem move_joint_field (A : SmoothBasis) (J : Finset ℚ) (d : J → ℝ) (u : ℝ) :
    let K := combo (readings A J) d
    ∀ᵐ ω ∂K.law u, (projection A).Y (K.move u ω) = (projection A).Y ω :=
  combo_fixed (readings A J) d (fun i => move_field A i.val) u

theorem independent_field (A : SmoothBasis) :
    IndepFun (path A) (projection A).Y freeSource := by
  apply independent_path (projection A).Y_meas
  intro J d u
  exact (combo (readings A J) d).of_move (projection A).Y_meas u (move_joint_field A J d u)

theorem independent_joint (A : SmoothBasis) (hc : ∀ i, c i ∈ Ioo (0:ℝ) 2) :
    IndepFun (path A) (fun ω => ((projection A).Y ω,lengths A hc ω)) freeSource := by
  have hm := (projection A).Y_meas.prodMk (lengths_meas A hc)
  apply independent_path hm
  intro J d u
  let K := combo (readings A J) d
  apply K.of_move hm
  filter_upwards [move_joint_field A J d u,K.move_lengths u hc] with ω h k
  exact Prod.ext h k

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
