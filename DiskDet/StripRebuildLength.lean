import DiskDet.StripLateralLaw

/-! Reconstruct the whole boundary measure from an arbitrary continuous height profile and lateral data. -/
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


def piece (a : ℝ) (k : ℕ) (x : Data × Motion) : Measure B :=
  (source k x.1).withDensity (fun u => density a k (x.2,u))

theorem piece_meas (a : ℝ) (k : ℕ) : Measurable (piece a k) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let F : (Data × Motion) × B → ℝ≥0∞ :=
    fun z => s.indicator (fun u => density a k (z.1.2,u)) z.2
  have hf : Measurable F := by
    have ht : Measurable (fun z : (Data × Motion) × B => density a k (z.1.2,z.2)) :=
      (density_meas a k).comp (measurable_fst.snd.prodMk measurable_snd)
    exact ht.indicator (hs.preimage measurable_snd)
  have hm := hf.lintegral_kernel_prod_right' (κ := (source k).comap Prod.fst measurable_fst)
  convert hm using 1
  funext x
  rw [piece,withDensity_apply _ hs,Kernel.comap_apply]
  exact (lintegral_indicator hs _).symm

def length (a : ℝ) (x : Data × Motion) := Measure.sum (fun k => piece a k x)

theorem length_meas (a : ℝ) : Measurable (length a) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [length,Measure.sum_apply _ hs]
  exact Measurable.ennreal_tsum (fun k => (Measure.measurable_coe hs).comp (piece_meas a k))

theorem length_free (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :
    length a (lateral A ha z.1,absolutePath A (drift a) z) =
      (projection A).freeLength ha z.2 z.1 := rfl

end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
