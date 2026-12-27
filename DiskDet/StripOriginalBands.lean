import DiskDet.StripOriginalChart

/-! Continuous field changes on bounded strip intervals and the local chaos limits. -/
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

namespace Original

open FunctionField HarmonicMass

local notation "M" => FiniteMeasure UniformEmbedding.Boundary

def changed (a : ℝ) (μ : M) (ω : Ω) (g : Motion) (k : ℕ) :=
  Fixed.weighted (band k μ) (tilt k (fullMean A 0 1 ω) (path A ω - g) a)

theorem change_on_side (ha : 0 < a) (ω : Ω) (g : Motion) (k : ℕ) {u : B}
    (hu : side k u) :
    (tilt k (fullMean A 0 1 ω) (path A ω - g) a u : ℝ≥0∞) = densityAt A a ω g u := by
  change ENNReal.ofReal (exp (-(a/2) * (fullMean A 0 1 ω +
    (path A ω - g) (stopped k u)) + (1+a^2/4)*log (cosh (stopped k u)))) = _
  have he : a/2 * boundaryCharge a = 1 + a^2/4 := by
    unfold boundaryCharge
    field_simp
    ring
  rw [densityAt,changeAt,ContinuousMap.sub_apply,stopped_eq hu,
    jac_eq (show regular u from ⟨hu.1,hu.2.1⟩),← he]
  congr 2
  ring

theorem changed_eq (ha : 0 < a) (μ : M) (ω : Ω) (g : Motion) (k : ℕ) :
    (changed A a μ ω g k).toMeasure = (unscaled A a μ ω g).restrict {u | side k u} := by
  have hs : {u | side k u} ∩ {u | regular u} = {u | side k u} :=
    inter_eq_self_of_subset_left (fun _ h => ⟨h.1,h.2.1⟩)
  change (band k μ).toMeasure.withDensity (fun u =>
    (tilt k (fullMean A 0 1 ω) (path A ω - g) a u : ℝ≥0∞)) = _
  rw [band,FiniteMeasure.restrict_measure_eq,FiniteMeasure.toMeasure_map,
    unscaled,Measure.restrict_restrict (side_meas k),hs]
  ext s h
  rw [withDensity_apply _ h,Measure.restrict_restrict h,Measure.restrict_apply h,
    withDensity_apply _ (h.inter (side_meas k))]
  exact lintegral_congr_ae ((ae_restrict_mem (h.inter (side_meas k))).mono
    fun _ hu => change_on_side A ha ω g k hu.2)

theorem local_subcritical (ha : a ∈ Ioo (0:ℝ) 2) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) (g : Motion) (k : ℕ) :
    InProbability freeSource (fun n ω => changed A a (arcLength A a (v n) ω) ω g k)
      (fun ω => changed A a (lengthLimit ha ω) ω g k) := by
  intro u hu
  obtain ⟨s,hs,h⟩ := subcritical_arcLength_weak A ha hv ht u hu
  refine ⟨s,hs,?_⟩
  filter_upwards [h,length_properties ha] with ω hω hμ
  exact weighted_limit (band_limit hω hμ.2.1 k) tendsto_const_nhds

theorem local_critical {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto c atTop (𝓝 2)) (g : Motion) (k : ℕ) :
    InProbability freeSource (fun n ω => changed A (c n) ((low (hc n)).value ω) ω g k)
      (fun ω => changed A 2 (high.value ω) ω g k) :=
  removed_limit A (fun ω => path A ω - g) hc ht k

end Original
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
