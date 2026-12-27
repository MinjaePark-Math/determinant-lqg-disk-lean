import DiskDet.StripOriginalAmbient

/-! The disk-to-strip chart, its phase, and subtraction of the vertical mean. -/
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

namespace Original

open FunctionField HarmonicMass

def chart (z : ℂ) := Complex.log (CayleyKernel.f z)

theorem phase : chart Complex.I = (π : ℂ) * Complex.I := by
  have hn : 1 - Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have he : CayleyKernel.f Complex.I = -1 := by
    rw [CayleyKernel.f,MobiusChart.cayley,← mul_div_assoc,div_eq_iff hn,
      mul_add,Complex.I_mul_I]
    ring
  rw [chart,he,Complex.log_neg_one]

theorem positive (z : ↥Sobolev.D) : 0 < (CayleyKernel.f z.val).im := by
  rw [CayleyKernel.f,MobiusChart.cayley_im,Complex.normSq_one,Complex.normSq_eq_norm_sq]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
    (mem_ball_zero_iff.mp z.property) (by decide))) (Complex.normSq_pos.mpr (Radius.den z))

theorem inside_strip (z : ↥Sobolev.D) : (chart z.val).im ∈ Ioo 0 π := by
  rw [chart,Complex.log_im]
  have hp := positive z
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hp.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')⟩
  intro h
  have := Complex.arg_eq_zero_iff.mp h.symm
  simp [hp.ne'] at this

theorem horizontal (z : ↥Sobolev.D) : (chart z.val).re = time z.val :=
  (Complex.log_re _).trans (cayley_clock z)

theorem jacobian (z : ↥Sobolev.D) : log ‖deriv chart z.val‖ = Radius.jac z.val := by
  have hm := Complex.mem_slitPlane_iff.mpr (Or.inr (positive z).ne')
  have hd := (Complex.hasDerivAt_log hm).comp z.val
    (CayleyKernel.derivative (mem_ball_zero_iff.mp z.property))
  rw [← log_jac,show chart = Complex.log ∘ CayleyKernel.f from rfl,hd.deriv,
    (CayleyKernel.derivative (mem_ball_zero_iff.mp z.property)).deriv,div_eq_mul_inv,mul_comm,div_eq_mul_inv]

theorem vertical (t : ℝ) :
    ∀ᵐ ω ∂freeSource, path A ω t + fullMean A 0 1 ω = fullMean A 0 (exp t) ω := by
  filter_upwards [modification A t] with ω h
  simp only [radial,Pi.sub_apply,meanAt,exp_zero] at h
  exact (eq_sub_iff_add_eq.mp h)

theorem disk_correction (a : ℝ) (g : Motion) (z : ↥Sobolev.D) :
    ∀ᵐ ω ∂freeSource, changeAt A a ω g z.val =
      g (chart z.val).re - fullMean A 0 (exp (chart z.val).re) ω +
        boundaryCharge a * log ‖deriv chart z.val‖ := by
  filter_upwards [vertical A (time z.val)] with ω h
  rw [horizontal,jacobian,← h,changeAt,sub_add_eq_sub_sub]

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
