import DiskDet.ForecastLimit

/-! # Conditional reconstruction as a function of the observed field -/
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

def adjust (i : ℕ × ℕ) : H0 → Output :=
  Function.uncurry (amend hb L i.2) ∘ fun w => ((extract B i.1 i.2 w).2,w)

theorem adjust_meas (i : ℕ × ℕ) : Measurable (adjust B L hb i) :=
  (amend_meas hb L i.2).comp ((measurable_extract B i.1 i.2).snd.prodMk measurable_id)

theorem adjust_law {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) (i : ℕ × ℕ) :
    let d := radial_admissible ha hra hζ
    let e := radial_admissible hb hrb hζ
    (weightedPair B det ζ L a b ha hb i).map (adjust B L hb i ∘ centerField B) =
      (tilted (diskData B d) (diskData B e) ζ i).map (revise B L hb i) := by
  intro d e
  rw [← Measure.map_map (adjust_meas B L hb i) (measurable_centerField B),
    weighted_center B L ha hb hdet hζ hra hrb i,radialTilt,reweighted_eq B hdet d e,
    Measure.map_map (adjust_meas B L hb i) (measurable_centeredSample B)]
  have hu : tilted (diskData B d) (diskData B e) ζ i ≪
      sampleLaw a.q (radialRecord ha).toMeasure := withDensity_absolutelyContinuous _ _
  apply Measure.map_congr
  filter_upwards [hu.ae_le (extract_sample B d i.1 i.2)] with z hz
  simp only [Function.comp_apply] at hz
  simp only [Function.comp_apply,adjust,revise,hz]

end Forecast

end DiskDet.Sobolev.Change

