import DiskDet.StripMoveDensity
import DiskDet.StripAdjustedLength

/-! Uniform domination of the regularized lateral measures after the noise transport. -/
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

def delta (a u r : ℝ) := |-(a/2)*u| * L.C * r

theorem move_bounds (u : ℝ) (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∀ᵐ ω ∂L.law u,
      ENNReal.ofReal (exp (-L.delta a u r)) • (approx A a r k ω).toMeasure ≤
        (approx A a r k (L.move u ω)).toMeasure ∧
      (approx A a r k (L.move u ω)).toMeasure ≤
        ENNReal.ofReal (exp (L.delta a u r)) • (approx A a r k ω).toMeasure := by
  have h₀ := line_all A ha hr k
  have h {x : ℝ} (hx : x ≠ 0) : |-(a/2) * u * L.response r x| ≤ L.delta a u r := by
    rw [L.response_eq hx hr,abs_mul,delta,mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.bound hx hr) (abs_nonneg _)
  filter_upwards [(L.ac u).ae_le h₀,(L.move_preserving u).quasiMeasurePreserving.ae h₀,
    L.move_density u ha hr k] with ω h₁ h₂ he
  constructor <;> apply Measure.le_iff.mpr <;> intro E hE <;>
    rw [Measure.smul_apply,smul_eq_mul,h₁ E hE,h₂ E hE,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] <;>
    apply lintegral_mono_ae <;>
    filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae line_regular,
      ae_restrict_mem (region_meas k hE)] with x e hx hs <;> rw [e hs.1]
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (abs_le.mp (h hx.1)).1)) le_rfl
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (abs_le.mp (h hx.1)).2)) le_rfl

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
