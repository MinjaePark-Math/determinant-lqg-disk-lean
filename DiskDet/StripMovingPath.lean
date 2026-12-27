import DiskDet.StripMovingMean

/-! Simultaneous translation of the vertical path for all real times. -/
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

def dilation (b : ℝ) := zoom 0 (exp_pos b)

theorem mean_at (b t : ℝ) : ∀ᵐ ω ∂freeSource,
    meanAt A t (move A (dilation b) ω) =
      meanAt A (b+t) ω - (dilation b).scalar ω.2 := by
  rw [meanAt,meanAt,exp_add]
  exact full_mean A (exp_pos b) (exp_pos t)

theorem anchor (b : ℝ) : ∀ᵐ ω ∂freeSource,
    fullMean A 0 1 (move A (dilation b) ω) =
      fullMean A 0 1 ω + path A ω b - (dilation b).scalar ω.2 := by
  filter_upwards [mean_at A b 0,Original.vertical A b] with ω h he
  simp only [meanAt,exp_zero,add_zero] at h
  rw [h,← he,add_comm (path A ω b)]

theorem fixed_time (b t : ℝ) : ∀ᵐ ω ∂freeSource,
    path A (move A (dilation b) ω) t = path A ω (b+t) - path A ω b := by
  filter_upwards [mean_at A b t,mean_at A b 0,modification A (b+t),modification A b,
    (preserving A (dilation b)).quasiMeasurePreserving.ae (modification A t)]
      with ω h h₀ h₁ h₂ h₃
  rw [add_zero] at h₀
  rw [h₃,h₁,h₂,radial,radial,radial,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,h,h₀]
  abel

theorem all_times (b : ℝ) : ∀ᵐ ω ∂freeSource, ∀ t : ℝ,
    path A (move A (dilation b) ω) t = path A ω (b+t) - path A ω b := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => fixed_time A b (q:ℝ))] with ω h
  have he : (fun t => path A (move A (dilation b) ω) t) =
      (fun t => path A ω (b+t) - path A ω b) :=
    Rat.denseRange_cast.equalizer (path A _).continuous
      (((path A ω).continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
        (funext h)
  exact congrFun he

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
