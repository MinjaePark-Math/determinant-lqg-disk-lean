import DiskDet.StripTiltLimit

/-! Laplace transforms of the radial projection on events invariant in probability under tilting. -/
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

theorem exp_integrable (u : ℝ) : Integrable (fun ω => exp (u * L.Y ω)) freeSource := by
  apply mgf_pos_iff.mp
  rw [mgf_gaussianReal L.linear.gaussian]
  exact exp_pos _

theorem tilted_mgf {E : Set Ω} (he : MeasurableSet E) (u : ℝ) :
    mgf L.Y (freeSource.restrict E) u =
      exp (u^2 * variance L.Y freeSource/2) * ((L.law u) E).toReal := by
  have h : ENNReal.ofReal (mgf L.Y (freeSource.restrict E) u) =
      ENNReal.ofReal (exp (u^2 * variance L.Y freeSource/2)) * (L.law u) E := by
    rw [mgf,ofReal_integral_eq_lintegral_ofReal (L.exp_integrable u).restrict
      (ae_of_all _ fun _ => (exp_pos _).le),law,changeNoise,withDensity_apply _ he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro ω
    simp only [Function.comp_apply,HalfPlane.tilt]
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_sub_cancel]
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (show 0 ≤ mgf L.Y (freeSource.restrict E) u from
    integral_nonneg fun _ => (exp_pos _).le),ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at h'
  exact h'

theorem restricted_mgf {E : Set Ω} (he : MeasurableSet E)
    (hi : ∀ u, (L.law u) E = freeSource E) :
    mgf L.Y (freeSource.restrict E) = mgf L.Y (freeSource E • freeSource) := by
  funext u
  rw [L.tilted_mgf he,hi,mgf,integral_smul_measure,smul_eq_mul,mul_comm]
  congr 1
  have h := L.tilted_mgf MeasurableSet.univ u
  rw [Measure.restrict_univ,measure_univ,ENNReal.toReal_one,mul_one] at h
  exact h.symm

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
