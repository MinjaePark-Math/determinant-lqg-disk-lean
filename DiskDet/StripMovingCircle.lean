import DiskDet.StripMovingMultiplier

/-! Realizing the harmonic chaos change on the same two Gaussian sequences. -/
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

theorem observations (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource,
    Palm.observe (move A (dilation b) ω).2 =
      Palm.pulled t (image t b) 0 Palm.rays (ω.2,-(dilation b).scalar ω.2) := by
  filter_upwards [path_transform A (dilation b),second.quasiMeasurePreserving.ae
    RadialMeasure.regular_ae,(second.comp (preserving A (dilation b))).quasiMeasurePreserving.ae
      RadialMeasure.regular_ae] with ω h he hw
  funext i
  have hz := Palm.rays_lt i
  have hm := normalize_interior t (image t b) hz
  change (move A (dilation b) ω).2 ∉ _ at hw
  change ω.2 ∉ _ at he
  rw [Palm.observe,Palm.pulled,obs_eq hw hz,obs_eq he hm,zero_mul,add_zero,
    image_eq t b hz.le,← sub_eq_add_neg]
  exact h ⟨_,mem_ball_zero_iff.mpr hz⟩

theorem read_limit : ∀ᵐ x ∂Pstd,
    Palm.lengthOf ha.1 ha.2 (Palm.observe x) = (sub_limit ha.1 ha.2 x).toMeasure := by
  filter_upwards [Palm.lengthOf_exact ha.1 ha.2] with x hx
  have he := hx 0
  change Palm.lengthOf ha.1 ha.2 (fun i => Palm.observe x i + 0) =
    Palm.stretch a 0 • (sub_limit ha.1 ha.2 x).toMeasure at he
  simpa [Palm.stretch] using he

theorem harmonic_length (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource,
    (radialCircle ha (move A (dilation b) ω)).toMeasure =
      Palm.stretch a (-(dilation b).scalar ω.2) • (((radialCircle ha ω).toMeasure.map
        (TripleAction.edge (image t b) t)).withDensity (multiplier a t (image t b))) := by
  have ho := second.comp (preserving A (dilation b))
  filter_upwards [observations A t b,second.quasiMeasurePreserving.ae
    (uncharged ha t (image t b)),ho.quasiMeasurePreserving.ae (read_limit ha),
    second.quasiMeasurePreserving.ae (circle_eq_sub_limit ha),
    ho.quasiMeasurePreserving.ae (circle_eq_sub_limit ha)] with ω hobs h h₀ h₁ h₂
  have hv : radialCircle ha ω = sub_limit ha.1 ha.2 ω.2 := h₁
  have hw : radialCircle ha (move A (dilation b) ω) =
      sub_limit ha.1 ha.2 (move A (dilation b) ω).2 := h₂
  rw [hw,hv]
  exact h₀.symm.trans ((congrArg (Palm.lengthOf ha.1 ha.2) hobs).trans (h _))

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
