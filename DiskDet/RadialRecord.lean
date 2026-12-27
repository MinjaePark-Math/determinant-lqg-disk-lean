import DiskDet.RadialVersionChoice
import DiskDet.DiskFromCutoffs

/-! # The radial probability record at the boundary charge -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

variable {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2)

theorem radial_charge_pos {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 2) : 0 < boundaryCharge u :=
  lt_of_lt_of_le (by norm_num) (charge_lower hu.1)

/-- The coordinate and normalized length law from the biased Fourier construction. -/
def radialRecord (hβ : β ∈ Ioo (0:ℝ) 2) : ProbabilityMeasure Record :=
  ⟨Shift.law (boundaryCharge β) β (circle hβ) (circle_meas hβ),
    (circle_formula hβ (radial_charge_pos hβ) (Complex.isPrimitiveRoot_exp 3 (by decide))).1⟩

theorem radial_pushforward :
    (radialRecord hβ).toMeasure = (Insert.biasLaw β (circle hβ)).map
      ((Subcritical.KernelLength.data (insertedKernel (boundaryCharge β) β
        (circle hβ) (circle_meas hβ))).state ∘ Subcritical.affine (boundaryCharge β) β) :=
  law_eq_bias (circle_meas hβ) (radial_charge_pos hβ) (circle_perimeter hβ)

theorem radial_formula {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Formula (radialRecord hβ).toMeasure ζ (boundaryCharge β) (speed (boundaryCharge β) β)
      (power β) :=
  (circle_formula hβ (radial_charge_pos hβ) hζ).2

theorem radial_admissible {a : Charges} (h : a.β ∈ Ioo (0:ℝ) 2)
    (hr : a.r = boundaryCharge a.β) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Admissible (radialRecord h).toMeasure a ζ (power a.β) := by
  refine ⟨hζ,?_,?_⟩
  · unfold rate speed
    exact div_nonneg (mul_nonneg h.1.le a.hr.le) (by norm_num)
  · rw [rate,hr]
    exact radial_formula h hζ

end DiskDet.Sobolev.Change

