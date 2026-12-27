import DiskDet.StripPinnedRead

/-! Each one-time radial transport leaves the full lateral field fixed. -/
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

theorem move_pinned (A : SmoothBasis) (t u : ℝ) :
    ∀ᵐ ω ∂(atTime A t).law u, Upper.pinField A ((atTime A t).move u ω) =
      Upper.pinField A ω - u • pinnedVector A t := by
  filter_upwards [move_disk A t u,(atTime A t).move_eval u (full_meas A 0 1)
    (full_linear A 0 one_pos)] with ω h k
  have hb : base A t = covariance (fullMean A 0 1) (atTime A t).Y freeSource := by
    rw [base,meanAt,exp_zero]
    rfl
  rw [Upper.pinField,Upper.pinField,h,k,← hb,pinnedVector]
  module

theorem trace_integrable (g : Motion) (f : Test) :
    IntegrableOn (fun z => g (time z) * f.val z) Sobolev.D := by
  apply Sobolev.Chart.test_integrable
  exact continuousOn_iff_continuous_restrict.mpr (g.continuous.comp clock_cont)

theorem move_field (A : SmoothBasis) (t u : ℝ) :
    ∀ᵐ ω ∂(atTime A t).law u, (projection A).Y ((atTime A t).move u ω) =
      (projection A).Y ω := by
  filter_upwards [move_pinned A t u,move_path A t u] with ω h k
  apply dual_ext
  intro f
  rw [Projection.Y_read,Projection.Y_read]
  change readTest f (Upper.pinField A _) - (∫ z in Sobolev.D,
    path A ((atTime A t).move u ω) (time z) * f.val z) =
    readTest f (Upper.pinField A ω) - (∫ z in Sobolev.D, path A ω (time z) * f.val z)
  rw [h,k,map_sub,map_smul,smul_eq_mul,pinned_read,← integral_const_mul]
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,sub_mul,mul_assoc]
  rw [integral_sub (trace_integrable (path A ω) f) ((trace_integrable (Grid.ramp 0 t) f).const_mul u)]
  ring

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
