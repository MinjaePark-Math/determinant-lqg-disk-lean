import DiskDet.StripMovingExistence

/-! Harmonic identification of the recentered field at a third boundary insertion. -/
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

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

theorem harmonic_jac : Palm.HarmonicForm J Radius.jac := by
  refine ⟨?_,fun t => J_test t⟩
  intro z hz
  have hp : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := by rw [add_comm] at h; exact add_eq_zero_iff_eq_neg.mp h
    simpa [he] using mem_ball_zero_iff.mp hz
  have hm : 1 - z ≠ 0 := by
    intro h
    simpa [← sub_eq_zero.mp h] using mem_ball_zero_iff.mp hz
  have h₀ := (Palm.form_const (log 2)).harmonic z hz
  have h₁ := (show AnalyticAt ℂ (fun w : ℂ => 1+w) z by fun_prop).harmonicAt_log_norm hp
  have h₂ := (show AnalyticAt ℂ (fun w : ℂ => 1-w) z by fun_prop).harmonicAt_log_norm hm
  have hh := (h₀.add (h₁.const_smul (c := (-1:ℝ)))).add (h₂.const_smul (c := (-1:ℝ)))
  simpa only [Radius.jac,Pi.smul_def,Pi.add_def,smul_eq_mul,neg_one_mul,sub_eq_add_neg] using hh

def afterMap (a : ℝ) (g : Triple) (v : LocalDual) :=
  pull (pre target target g) target v +
    boundaryCharge a • localCode (logField target (pre target target g))

theorem pair_field (g : Triple) {x : V} (hx : Palm.regularSample x) (d : ℝ)
    (hv : Palm.recenter (stripOut a (Palm.view a g (x,d))) ∈ Palm.field_support.choose) :
    localPair a (Palm.view a g (x,d)) =
      afterMap a g (Palm.insertion a x (d + a * log 2)) := by
  obtain ⟨f,hf,he⟩ := Palm.toH_form hv
  apply (hf.add (harmonic_jac.mul a)).unique
    (((Palm.insertion_form a hx (d + a * log 2)).transform target
      (pre target target g)).add ((Palm.form_deriv target (pre target target g)).mul (boundaryCharge a)))
  intro i
  rw [he,stripOut,Palm.view_explicit,Palm.normalize_back g (Palm.rays_lt i).le,
    Palm.derivative_back g (Palm.rays_lt i),obs_eq hx.1 (normalize_interior g target (Palm.rays_lt i))]
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
