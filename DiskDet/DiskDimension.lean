import DiskDet.RadialDimension

/-! # The dimension statistic on the fixed-perimeter disk laws -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace RadialDimension
open SequenceLaw Gaussian Translation


open PerimeterDimension ThreePoint Retained

variable (B : SmoothBasis) {β γ : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (g : γ ∈ Ioo (0:ℝ) 2)

def toPerimeter (ν : ProbabilityMeasure Boundary) : Perimeter := ν.toFiniteMeasure

theorem embed : MeasurableEmbedding toPerimeter := by
  letI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  letI : CompactSpace (ProbabilityMeasure Boundary) := WeakCompactness.probability_compact
  have hc : Continuous toPerimeter := ProbabilityMeasure.toFiniteMeasure_continuous
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply hc.isClosedEmbedding
  intro μ ν he
  exact ProbabilityMeasure.toMeasure_injective (congrArg underlying he)

def law (q : ℝ) := (qDisk B (ensemble h) q β 1).toMeasure.map Prod.snd

theorem perimeter_eq (q : ℝ) :
    law B h q = (unitLaw h).map toPerimeter := by
  rw [law,qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map measurable_snd (continuous_addGaussian q).measurable]
  change ((scaled (ensemble h) β 1).toMeasure.prod (gaussianLaw B.e).toMeasure).map
    (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
    scaled,ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd
      (background_continuous β 1).measurable,ensemble,ProbabilityMeasure.coe_mk,
    Measure.map_map (measurable_snd.comp (background_continuous β 1).measurable) (sample_meas h),
    unitLaw,← sampled h,Measure.map_map measurable_snd (draw_meas h),
    Measure.map_map embed.measurable (measurable_snd.comp (draw_meas h))]
  apply congrArg (Measure.map · (ThreePoint.source h))
  funext x
  change (1 : ℝ≥0) • (draw h x).2.toFiniteMeasure = (draw h x).2.toFiniteMeasure
  rw [one_smul]

theorem disk_dimension (q : ℝ) :
    ∀ᵐ z ∂(qDisk B (ensemble h) q β 1).toMeasure,
      (underlying z.2).support = univ ∧
      fullMassDimension (underlying z.2) = ENNReal.ofReal (1-β^2/4) := by
  have hm : MeasurePreserving Prod.snd (qDisk B (ensemble h) q β 1).toMeasure
      ((unitLaw h).map toPerimeter) := ⟨measurable_snd,perimeter_eq B h q⟩
  apply hm.quasiMeasurePreserving.ae (p := fun ν => (underlying ν).support = univ ∧
    fullMassDimension (underlying ν) = ENNReal.ofReal (1-β^2/4))
  apply embed.ae_map_iff.mpr
  filter_upwards [unit_dimension h,unit_full h] with ν hd hf
  letI : ν.toMeasure.IsOpenPosMeasure := hf
  exact ⟨Measure.support_eq_univ (μ := ν.toMeasure),hd⟩

theorem disk_singular (B' : SmoothBasis) (q q' : ℝ) (hne : β ≠ γ) :
    ((qDisk B (ensemble h) q β 1).toMeasure.map Prod.snd).MutuallySingular
      ((qDisk B' (ensemble g) q' γ 1).toMeasure.map Prod.snd) := by
  change (law B h q).MutuallySingular (law B' g q')
  rw [perimeter_eq,perimeter_eq]
  exact embed.mutuallySingular_map (unit_singular h g hne)

end RadialDimension

end DiskDet.Sobolev.Change

