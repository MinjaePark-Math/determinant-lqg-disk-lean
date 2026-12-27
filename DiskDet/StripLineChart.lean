import DiskDet.StripWindowLaw

/-! Boundary coordinates on the line away from the poles. -/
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

def atLine (x : ℝ) : B := rim.symm (Semicircle.edge x)

theorem atLine_cont : Continuous atLine := rim.symm.continuous.comp Semicircle.edge_cont

theorem atLine_eval {x : ℝ} (hx : x ≠ 0) :
    regular (atLine x) ∧ time (atLine x).val = log |x| ∧
      Radius.jac (atLine x).val = correction x - log |x| := by
  have hi : 0 ≤ (x:ℂ).im := by simp
  have hn := Semicircle.den hi
  have hp : 1 + (atLine x).val = 2 * (x:ℂ) / (x + Complex.I) := by
    change 1 + Semicircle.chart x = _
    unfold Semicircle.chart
    field_simp
    ring
  have hm : 1 - (atLine x).val = 2 * Complex.I / (x + Complex.I) := by
    change 1 - Semicircle.chart x = _
    unfold Semicircle.chart
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hp]; exact div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hx)) hn
  · rw [hm]; exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hn
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  simp only [time,Radius.jac,hp,hm,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,show ‖(2:ℂ)‖ = (2:ℝ) from by norm_num,mul_one,correction_eq hi,log_div h2 (norm_ne_zero_iff.mpr hn),
    log_div (mul_ne_zero h2 (abs_ne_zero.mpr hx)) (norm_ne_zero_iff.mpr hn),
    log_mul h2 (abs_ne_zero.mpr hx)]
  constructor <;> ring

def region (k : ℕ) (E : Set B) := {x : ℝ | side k (atLine x) ∧ atLine x ∈ E}

theorem region_meas (k : ℕ) {E : Set B} (he : MeasurableSet E) :
    MeasurableSet (region k E) :=
  ((side_meas k).inter he).preimage atLine_cont.measurable

end Fixed
end Radius
end DiskDet.TripleAction.Strip
