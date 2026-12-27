import DiskDet.ForecastLaw
import DiskDet.ForecastMap

/-! # Changing the charge and reconstructing the full radial disk -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Forecast

open SequenceLaw RecoveredModes
open scoped ProbabilityTheory

open ThreePoint
variable (B : SmoothBasis) (L : ℝ≥0) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

theorem cross_disk {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
    (hrb : b.r = boundaryCharge b.β) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (weightedPair B det ζ L a b ha hb i).map
        (giveLength L ∘ adjust B L hb i ∘ centerField B)) ∧
      Tendsto laws atTop (𝓝 (qDisk B (ensemble hb) b.q b.β L)) := by
  obtain ⟨laws,hE,hc⟩ := joint_limit B L ha hb hζ hra hrb
  refine ⟨fun i => (laws i).map (giveLength_cont L).measurable.aemeasurable,fun i => ?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,hE,← adjust_law B L ha hb hdet hζ hra hrb i,
      Measure.map_map (giveLength_cont L).measurable
        ((adjust_meas B L hb i).comp (measurable_centerField B))]
  · let μ := ProjectionLimit.asProbability ((sampleLaw b.q (radialRecord hb).toMeasure).map
      (ideal hb L B)) (Measure.isProbabilityMeasure_map (ideal_meas hb L B).aemeasurable)
    have he : μ.map (giveLength_cont L).measurable.aemeasurable = qDisk B (ensemble hb) b.q b.β L :=
      ProbabilityMeasure.toMeasure_injective (ideal_law B L hb hrb)
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws μ hc (giveLength_cont L)
    rw [he] at ht
    exact ht

theorem cross_energy (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
    (hrb : b.r = boundaryCharge b.β) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (weightedPair B energyDet ζ L a b ha hb i).map
        (giveLength L ∘ adjust B L hb i ∘ centerField B)) ∧
      Tendsto laws atTop (𝓝 (qDisk B (ensemble hb) b.q b.β L)) :=
  cross_disk B L ha hb energyDet_formula hζ hra hrb

end Forecast

end DiskDet.Sobolev.Change

