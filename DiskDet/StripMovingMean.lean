import DiskDet.StripMovingHarmonic
import DiskDet.StripMovingBulk

/-! Exact transport of the coupled free-field averages under all positive dilations. -/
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

open scoped InnerProductSpace
open GaussianSeries
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local notation "H" => Lp ℝ 2 Pstd
local notation "G" => Lp ℝ 2 freeSource
variable (hr : 0 < r) (hs : 0 < s)

include hs in
theorem mean_identity :
    liftHarmonic A (zoom 0 hr) (meanVector 0 s) =
      liftSecond (meanVector 0 (r*s)) - scalarVector (zoom 0 hr) := by
  let R := (liftHarmonic A (zoom 0 hr)).toContinuousLinearMap
  let S := liftSecond.toContinuousLinearMap
  let b := scalarVector (zoom 0 hr)
  have he : (∫ θ in Ioo 0 π, R (arcVector 0 s θ)) =
      ∫ θ in Ioo 0 π, S (arcVector 0 (r*s) θ) - b := by
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun _ h => arc_transform A hr hs h)
  have hm : volume.real (Ioo (0:ℝ) π) = π := by
    simp [Measure.real,Real.volume_Ioo,Real.pi_pos.le]
  change R (meanVector 0 s) = S (meanVector 0 (r*s)) - b
  have hi := arcVector_integrable 0 (mul_pos hr hs)
  rw [meanVector,meanVector,map_smul,map_smul,← R.integral_comp_comm (arcVector_integrable 0 hs),
    he,integral_sub (S.integrable_comp hi) (integrable_const b),
    S.integral_comp_comm hi,setIntegral_const,hm,smul_sub,inv_smul_smul₀ pi_pos.ne']

include hs in
theorem harmonic_mean : ∀ᵐ ω ∂freeSource, harmonicMean 0 s (move A (zoom 0 hr) ω) =
    harmonicMean 0 (r*s) ω - (zoom 0 hr).scalar ω.2 := by
  have he := mean_identity A hr hs
  filter_upwards [Lp.coeFn_compMeasurePreserving (meanVector 0 s)
      (second.comp (preserving A (zoom 0 hr))),
    Lp.coeFn_compMeasurePreserving (meanVector 0 (r*s)) second,scalar_ae (zoom 0 hr),
    Lp.coeFn_sub (liftSecond (meanVector 0 (r*s))) (scalarVector (zoom 0 hr))]
      with ω h₁ h₂ h₃ h₄
  exact h₁.symm.trans ((congrArg (fun v : G => v ω) he).trans
    (h₄.trans (congrArg₂ (fun x y : ℝ => x-y) h₂ h₃)))

include hs in
theorem full_mean : ∀ᵐ ω ∂freeSource, fullMean A 0 s (move A (zoom 0 hr) ω) =
    fullMean A 0 (r*s) ω - (zoom 0 hr).scalar ω.2 := by
  filter_upwards [bulk_mean A hr hs,harmonic_mean A hr hs] with ω h₁ h₂
  rw [fullMean,fullMean,h₁,h₂,add_sub_assoc]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
