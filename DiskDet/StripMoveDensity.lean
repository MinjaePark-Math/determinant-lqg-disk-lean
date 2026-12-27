import DiskDet.StripMoveWindow

/-! The chart discrepancy cancels exactly when comparing the two realizations. -/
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

theorem move_density (u : ℝ) (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∀ᵐ ω ∂L.law u, ∀ᵐ x : ℝ ∂volume, side k (atLine x) →
      lineDensity A a r k (L.move u ω) x =
        ENNReal.ofReal (exp (-(a/2)*u*L.response r x)) * lineDensity A a r k ω x := by
  filter_upwards [L.move_difference u hr] with ω h
  filter_upwards [h,line_regular] with x hx he
  intro hs
  apply ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (exp_pos (discrepancy a r x))).ne'
    ENNReal.ofReal_ne_top |>.mp
  rw [density_identity A ha hr k _ he.1 hs,mul_left_comm,density_identity A ha hr k _ he.1 hs,
    hx,profile,profile,mul_left_comm (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 3
  ring

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
