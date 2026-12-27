import DiskDet.StripTiltTransport
import DiskDet.StripRamp

/-! Scalar observations of the disk and their covariance with a semicircle average. -/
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

open HarmonicMass
open scoped RealInnerProductSpace
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

theorem disk_meas (A : SmoothBasis) (f : H0 →L[ℝ] ℝ) :
    Measurable (f ∘ diskSample A) :=
  f.continuous.measurable.comp (sum_centeredLaw A).measurable

theorem disk_linear (A : SmoothBasis) (f : H0 →L[ℝ] ℝ) : LinearNoise (f ∘ diskSample A) := by
  refine ⟨probeVector (bulk A.e) f,probeVector harmonicImage f,
    probe_first _ (bulk_summable A.e A.ortho) _,probe_first _ harmonic_summable _,?_⟩
  have hp : MeasurePreserving (@Prod.fst (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_fst
  have hq : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd := measurePreserving_snd
  filter_upwards [hp.quasiMeasurePreserving.ae (probe_ae _ (bulk_summable A.e A.ortho) f),
    hq.quasiMeasurePreserving.ae (probe_ae _ harmonic_summable f),
    hq.quasiMeasurePreserving.ae harmonicDistribution_ae] with ω h k e
  rw [Function.comp_apply,diskSample,map_add,freeBulk,freeHarmonic,e,h,k]

theorem disk_mean (A : SmoothBasis) (f : H0 →L[ℝ] ℝ) (hr : 0 < r) :
    covariance (f ∘ diskSample A) (fullMean A 0 r) freeSource = f (rebase A 0 r) := by
  let X := f ∘ diskSample A
  let Y := fullMean A 0 r
  have hx : MemLp X 2 freeSource := (disk_linear A f).mem
  have hy : MemLp Y 2 freeSource := fullMean_mem A 0 r
  obtain ⟨V,h⟩ := pin_pair A 0 hr f
  have hv (s : ℝ) :
      variance X freeSource + s^2 * variance Y freeSource + 2 * (s * covariance X Y freeSource) =
        V + s^2 * fullVariance 0 hr + 2*s*f (rebase A 0 r) := by
    obtain ⟨v,he,heq⟩ := h 1 (-s)
    simp only [one_mul,neg_mul_neg] at he
    have hi : IdentDistrib (X + s • Y) id freeSource (gaussianReal 0 v) :=
      ⟨(hx.add (hy.const_smul s)).aemeasurable,measurable_id.aemeasurable,by
        rw [Measure.map_id]; exact he⟩
    have hm := hi.variance_eq.trans variance_id_gaussianReal
    rw [variance_add hx (hy.const_smul s),variance_smul,covariance_smul_right,heq] at hm
    linarith
  change covariance X Y freeSource = _
  linarith [hv 1,hv (-1)]

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
