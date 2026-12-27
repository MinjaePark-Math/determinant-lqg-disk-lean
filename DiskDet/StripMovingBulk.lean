import DiskDet.StripMovingProbe

/-! Almost sure dilation covariance of the zero-boundary field averages. -/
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
theorem bulk_identity :
    liftMoved A (zoom 0 hr) (bulkVector A 0 s) = liftFirst (bulkVector A 0 (r*s)) := by
  let L := liftMoved A (zoom 0 hr)
  let x := L (bulkVector A 0 s)
  let y := liftFirst (bulkVector A 0 (r*s))
  have hp (i : ℕ) : ⟪L (coord i),x-y⟫_ℝ = 0 := by
    unfold x y L
    have hi : ⟪coord i,bulkVector A 0 s⟫_ℝ = traceValue 0 s (A.e i) :=
      coord_series_inner _ (coeff_summable 0 hs A) i
    rw [inner_sub_right,LinearIsometry.inner_map_map,moved_pair A hr hs,hi,sub_self]
  have hm : ⟪x-y,x⟫_ℝ = 0 := by
    have hz := ((gaussian_mode_summable _ (coeff_summable 0 hs A)).hasSum.mapL
      L.toContinuousLinearMap).mapL (innerSL ℝ (x-y))
    refine hz.unique ?_
    convert (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) using 1
    funext i
    change ⟪x-y,L (Series.mode (coord i) (traceValue 0 s (A.e i)))⟫_ℝ = 0
    rw [scalar_mode,map_smul,real_inner_smul_right,real_inner_comm,hp,mul_zero]
  have he : ‖x‖^2 = ‖y‖^2 := by
    unfold x y
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map,bulk_sq A 0 hs,
      bulk_sq A 0 (mul_pos hr hs),← dilate_vector hr hs,LinearIsometryEquiv.norm_map]
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm x y] at hm
  change x = y
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real]
  linarith

include hs in
theorem bulk_mean : ∀ᵐ ω ∂freeSource,
    bulkMean A 0 s (move A (zoom 0 hr) ω) = bulkMean A 0 (r*s) ω := by
  have he := bulk_identity A hr hs
  filter_upwards [Lp.coeFn_compMeasurePreserving (bulkVector A 0 s)
    (first.comp (preserving A (zoom 0 hr))),
    Lp.coeFn_compMeasurePreserving (bulkVector A 0 (r*s)) first] with ω h₁ h₂
  exact h₁.symm.trans ((congrArg (fun v : G => v ω) he).trans h₂)

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
