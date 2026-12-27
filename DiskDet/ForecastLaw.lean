import DiskDet.ForecastTarget

/-! # The limiting law including the prescribed perimeter -/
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

def giveLength (L : ℝ≥0) (z : Output) : DiskPair :=
  (z.1,dilate L (forget (0,z.2)))

theorem giveLength_cont (L : ℝ≥0) : Continuous (giveLength L) := by
  have hc : Continuous forget := ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd
  exact continuous_fst.prodMk ((continuous_dilate L).comp (hc.comp (continuous_const.prodMk continuous_snd)))

variable (B : SmoothBasis) (L : ℝ≥0) {b : Charges} (hb : b.β ∈ Ioo (0:ℝ) 2)

theorem all_read {P : Measure State} [IsProbabilityMeasure P] {ζ : ℂ} {r : ℝ}
    (e : Admissible P b ζ r) :
    ∀ᵐ z ∂sampleLaw b.q P, Subcritical.Raw.read B (centeredSample B z) = z.2.1 := by
  filter_upwards [ae_all_iff.mpr (fun m => extract_sample B e 0 m)] with z hz
  funext j
  exact congrArg (fun p => p.2 (⟨j,by omega⟩ : Fin (2*(j+1)))) (hz (j+1))

theorem ideal_law (hr : b.r = boundaryCharge b.β) :
    ((sampleLaw b.q (radialRecord hb).toMeasure).map (ideal hb L B)).map (giveLength L) =
      (qDisk B (ensemble hb) b.q b.β L).toMeasure := by
  have e := radial_admissible hb hr (Complex.isPrimitiveRoot_exp 3 (by decide))
  rw [Measure.map_map (giveLength_cont L).measurable (ideal_meas hb L B),
    ← reconstruct_law B L hb]
  change _ = ((sampleLaw b.q (radialRecord hb).toMeasure).map (centeredSample B)).map _
  rw [Measure.map_map (assemblePair_meas hb B L) (measurable_centeredSample B)]
  apply Measure.map_congr
  filter_upwards [all_read B e] with z hz
  simp only [Function.comp_apply,assemblePair,hz]
  rfl

end Forecast

end DiskDet.Sobolev.Change

