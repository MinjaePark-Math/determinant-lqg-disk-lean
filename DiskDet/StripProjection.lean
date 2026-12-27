import DiskDet.StripKernels

/-! Measurable lateral lengths on the existing free-field probability space. -/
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
open Semicircle Real
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure BoundaryPoint
local notation "Flow" => C(ℝ,ℝ)

abbrev Motion := C(ℝ,ℝ)
instance motionSpace : MeasurableSpace Motion := borel _
instance motionBorel : BorelSpace Motion := ⟨rfl⟩

structure Projection where
  basis : SmoothBasis
  path : FreeSample → Motion
  meas : Measurable path

namespace Projection
variable (p : Projection)

def multiplierAt (a : ℝ) (k : ℕ) (x : FreeSample) (u : B) :=
  tilt k (fullMean p.basis 0 1 x) (p.path x) a u

theorem multiplier_meas (a : ℝ) (k : ℕ) :
    Measurable (Function.uncurry (fun x u => (p.multiplierAt a k x u : ℝ≥0∞))) := by
  have hp : Measurable (fullMean p.basis 0 1) :=
    ((Lp.stronglyMeasurable (bulkVector p.basis 0 1)).measurable.comp measurable_fst).add
      ((Lp.stronglyMeasurable (meanVector 0 1)).measurable.comp measurable_snd)
  have ht : Measurable (fun z : FreeSample × B => stopped k z.2) :=
    (stopped_cont k).measurable.comp measurable_snd
  have he : Measurable (fun z : FreeSample × B => p.path z.1 (stopped k z.2)) :=
    (show Continuous (fun z : Motion × ℝ => z.1 z.2) from
      continuous_fst.eval continuous_snd).measurable.comp
        ((p.meas.comp measurable_fst).prodMk ht)
  change Measurable (fun z : FreeSample × B => ((exp (-(a/2) *
    (fullMean p.basis 0 1 z.1 + p.path z.1 (stopped k z.2)) +
      (1+a^2/4) * log (cosh (stopped k z.2)))).toNNReal : ℝ≥0∞))
  exact (measurable_const.mul ((hp.comp measurable_fst).add he) |>.add
    (measurable_const.mul (Real.continuous_cosh.measurable.comp ht).log)).exp.ennreal_ofReal

def lateral (a : ℝ) (d : Source) : Lateral FreeSample where
  part k := (d.raw k).withDensity (fun x u => p.multiplierAt a k x u)
  sf k := by infer_instance
  finite k x := by
    rw [Kernel.withDensity_apply _ (p.multiplier_meas a k)]
    exact (remove k p.basis p.path a d.value x).property

theorem lateral_eq (a : ℝ) (d : Source) (k : ℕ) (x : FreeSample) :
    (p.lateral a d).part k x = (remove k p.basis p.path a d.value x).toMeasure :=
  Kernel.withDensity_apply _ (p.multiplier_meas a k) x

theorem bands_converge {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) (k : ℕ) :
    InProbability freeSource (fun n => (p.lateral (c n) (low (hc n))).onBand k)
      ((p.lateral 2 high).onBand k) := by
  have he (a : ℝ) (d : Source) : (p.lateral a d).onBand k =
      remove k p.basis p.path a d.value :=
    funext fun x => FiniteMeasure.toMeasure_injective (p.lateral_eq a d k x)
  simp only [he]
  exact removed_limit _ _ hc ht k

end Projection
end Fixed
end Radius
end DiskDet.TripleAction.Strip
