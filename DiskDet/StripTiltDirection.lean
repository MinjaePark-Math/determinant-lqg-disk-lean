import DiskDet.StripResidual
import DiskDet.StripCompareLines

/-! Gaussian tilts with vanishing covariance against the lateral cutoff. -/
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

structure Direction (A : SmoothBasis) where
  Y : Ω → ℝ
  hm : Measurable Y
  linear : LinearNoise Y
  C : ℝ
  bound : ∀ {x r : ℝ}, x ≠ 0 → 0 < r →
    |covariance (difference A x r) Y freeSource| ≤ C * r

namespace Direction

def atTime (A : SmoothBasis) (t : ℝ) : Direction A where
  Y := DiameterGreen.radial A t
  hm := radial_meas A t
  linear := radial_linear A t
  C := 2*((exp t)⁻¹ + 1)
  bound := fun hx hr => (residual_error A hx hr t).trans (by rw [div_eq_mul_inv]; exact le_of_eq (by ring))

variable (L : Direction A)

def law (u : ℝ) := changeNoise L.Y u

theorem ac (u : ℝ) : L.law u ≪ freeSource := noise_ac _ _

instance prob (u : ℝ) : IsProbabilityMeasure (L.law u) := by
  have h := family_shift (X := fun _ : Unit => L.Y) (fun _ => L.hm) (fun _ => L.linear)
    L.hm L.linear u
  have he := congrArg (fun μ => μ univ) h
  have hm : Measurable (fun ω (_ : Unit) => L.Y ω - u * covariance L.Y L.Y freeSource) :=
    measurable_pi_lambda _ fun _ => L.hm.sub measurable_const
  dsimp only at he
  rw [Measure.map_apply hm MeasurableSet.univ,Measure.map_apply
    (measurable_pi_lambda _ fun _ => L.hm) MeasurableSet.univ,preimage_univ,preimage_univ,
    measure_univ (μ := freeSource)] at he
  exact ⟨he⟩

def response (r x : ℝ) :=
  (∫ ω, fieldDiff A r (ω,x) * L.Y ω ∂freeSource) -
    (∫ ω, fieldDiff A r (ω,x) ∂freeSource) * ∫ ω, L.Y ω ∂freeSource

theorem response_meas (hr : 0 < r) : Measurable (L.response r) := by
  exact ((((fieldDiff_meas A hr).mul (L.hm.comp measurable_fst)).stronglyMeasurable.integral_prod_left').measurable).sub
    ((fieldDiff_meas A hr).stronglyMeasurable.integral_prod_left'.measurable.mul measurable_const)

theorem response_eq {x : ℝ} (hx : x ≠ 0) (hr : 0 < r) :
    L.response r x = covariance (difference A x r) L.Y freeSource := by
  have he := fieldDiff_ae A hr hx
  rw [response,covariance_eq_sub (diff_mem A x r) L.linear.mem,
    integral_congr_ae he]
  exact congrArg (· - _) (integral_congr_ae (he.mul (EventuallyEq.refl _ L.Y)))

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
