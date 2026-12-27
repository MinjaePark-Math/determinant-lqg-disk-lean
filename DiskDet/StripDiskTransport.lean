import DiskDet.StripDiskMean

/-! The transport acts simultaneously on the Sobolev field and the continuous radial process. -/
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

open TopologicalSpace InnerProductSpace
open scoped RealInnerProductSpace

def vector (A : SmoothBasis) (t : ℝ) := rebase A 0 (exp t) - rebase A 0 1

theorem disk_radial (A : SmoothBasis) (f : H0 →L[ℝ] ℝ) (t : ℝ) :
    covariance (f ∘ diskSample A) (DiameterGreen.radial A t) freeSource = f (vector A t) := by
  rw [DiameterGreen.radial,covariance_sub_right (disk_linear A f).mem (mean_memLp A t)
    (mean_memLp A 0),meanAt,meanAt,exp_zero,disk_mean A f (exp_pos _),disk_mean A f one_pos,
    vector,map_sub]

theorem move_disk (A : SmoothBasis) (t u : ℝ) :
    ∀ᵐ ω ∂(atTime A t).law u,
      diskSample A ((atTime A t).move u ω) = diskSample A ω - u • vector A t := by
  let f := fun i => innerSL ℝ (denseSeq H0 i)
  filter_upwards [ae_all_iff.mpr fun i => (atTime A t).move_eval u
    (disk_meas A (f i)) (disk_linear A (f i))] with ω h
  let x := diskSample A ((atTime A t).move u ω)
  let y := diskSample A ω - u • vector A t
  have he : (fun a : H0 => inner ℝ a x) = (fun a => inner ℝ a y) := by
    apply (denseRange_denseSeq H0).equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext i
    change f i x = f i (diskSample A ω - u • vector A t)
    rw [map_sub,map_smul,smul_eq_mul,← disk_radial]
    exact h i
  exact ext_inner_left ℝ fun a => congrFun he a

theorem move_path (A : SmoothBasis) (t u : ℝ) :
    ∀ᵐ ω ∂(atTime A t).law u, path A ((atTime A t).move u ω) = path A ω - u • Grid.ramp 0 t := by
  let K := atTime A t
  have h (s : ℝ) : ∀ᵐ ω ∂K.law u, path A (K.move u ω) s = (path A ω - u • Grid.ramp 0 t) s := by
    filter_upwards [(K.ac u).ae_le (modification A s),
      (K.move_preserving u).quasiMeasurePreserving.ae (modification A s),
      K.move_eval u (radial_meas A s) (radial_linear A s)] with ω hw hk he
    change path A ω s = _ at hw
    change path A (K.move u ω) s = _ at hk
    rw [hk,he,ContinuousMap.sub_apply,ContinuousMap.smul_apply,hw,smul_eq_mul,
      show K.Y = DiameterGreen.radial A t from rfl,radial_cov]
    simp only [Grid.ramp,ContinuousMap.coe_mk,abs_zero,sub_zero]
    ring
  filter_upwards [ae_all_iff.mpr fun q : ℚ => h (q:ℝ)] with ω hω
  exact eval_embed.injective (funext hω)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
