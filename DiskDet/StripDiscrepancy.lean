import DiskDet.StripApproxLine

/-! Uniform comparison with the dilation-covariant integrand. -/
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

def discrepancy (a r x : ℝ) := (1+a^2/4)*(avg x r correction - correction x)

theorem discrepancy_bound (ha : a ∈ Ioo (0:ℝ) 2) (hr : 0 < r) (x : ℝ) :
    -(4*r) ≤ discrepancy a r x ∧ discrepancy a r x ≤ 4*r := by
  rw [← abs_le,discrepancy,abs_mul,abs_of_pos (show 0 < 1+a^2/4 by positivity)]
  have hc : 1+a^2/4 ≤ 2 := by nlinarith [ha.1,ha.2]
  exact (mul_le_mul hc (correction_error x hr) (abs_nonneg _) (by norm_num)).trans
    (by linarith)

theorem density_identity (ha : 0 < a) (hr : 0 < r) (k : ℕ) (ω : Ω)
    {x : ℝ} (hx : x ≠ 0) (hs : side k (atLine x)) :
    ENNReal.ofReal (exp (discrepancy a r x)) * lineDensity A a r k ω x =
      profile a r x (fieldDiff A r (ω,x)) := by
  have he : a/2 * boundaryCharge a = 1 + a^2/4 := by
    unfold boundaryCharge
    field_simp
    ring
  have hw : (tilt k (fullMean A 0 1 ω) (path A ω) a (atLine x) : ℝ≥0∞) =
      ENNReal.ofReal (exp (-(a/2)*(fullMean A 0 1 ω + path A ω (log |x|)) +
        (1+a^2/4)*(correction x - log |x|))) := by
    change ENNReal.ofReal (exp (-(a/2)*(fullMean A 0 1 ω + path A ω (stopped k (atLine x))) +
      (1+a^2/4)*log (cosh (stopped k (atLine x))))) = _
    obtain ⟨h,h₁,h₂⟩ := atLine_eval hx
    rw [stopped_eq hs,jac_eq h,h₁,h₂]
  rw [lineDensity,hw,mul_left_comm,profile,lengthDensity,rpow_def_of_pos hr,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add]
  congr 3
  simp only [discrepancy,fieldDiff]
  linear_combination -(avg x r correction) * he

theorem line_bounds (ha : a ∈ Ioo (0:ℝ) 2) (hr : 0 < r) (k : ℕ) {E : Set B}
    (he : MeasurableSet E) :
    ∀ᵐ ω ∂freeSource, ENNReal.ofReal (exp (-(4*r))) * (approx A a r k ω).toMeasure E ≤
      windowMass A a r (region k E) ω ∧ windowMass A a r (region k E) ω ≤
        ENNReal.ofReal (exp (4*r)) * (approx A a r k ω).toMeasure E := by
  filter_upwards [line_eval A ha.1 hr k he] with ω hw
  rw [hw,window_eval A a r k he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> apply lintegral_mono_ae <;>
    filter_upwards [ae_restrict_of_ae line_regular,ae_restrict_mem (region_meas k he)] with x hx hs
  · rw [← density_identity A ha.1 hr k ω hx.1 hs.1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (discrepancy_bound ha hr x).1)) le_rfl
  · rw [← density_identity A ha.1 hr k ω hx.1 hs.1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (discrepancy_bound ha hr x).2)) le_rfl

end Fixed
end Radius
end DiskDet.TripleAction.Strip
