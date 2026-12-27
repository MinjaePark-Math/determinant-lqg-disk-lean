import DiskDet.PerimeterTopology

/-! # Returning a unit perimeter to a disk of length L -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation


open ThreePoint Forecast Subcritical

variable (B : SmoothBasis) (L : ℝ≥0) {b : Charges} (hb : b.β ∈ Ioo (0:ℝ) 2)

theorem original_target :
    (qDisk B (ensemble hb) b.q b.β L).toMeasure.map (observePair B) =
      ((radialTarget B b hb).toMeasure.map (keep B hb)).map (giveLength L) := by
  rw [← centered_eq_target B L hb,
    Measure.map_map (keep_meas B hb) (measurable_centerField B),
    Measure.map_map (giveLength_cont L).measurable ((keep_meas B hb).comp (measurable_centerField B))]
  ext S hS
  rw [Measure.map_apply (observePair_meas B) hS,Measure.map_apply
    ((giveLength_cont L).measurable.comp ((keep_meas B hb).comp (measurable_centerField B))) hS]
  apply measure_congr
  filter_upwards [original B hb L b.hq S hS] with z hz
  exact propext hz

def resize (p : ProbabilityMeasure Output) : Ensemble :=
  p.map (giveLength_cont L).measurable.aemeasurable

theorem resize_field (p : ProbabilityMeasure Output) :
    (resize L p).toMeasure.map Prod.fst = (fieldLaw p).toMeasure := by
  rw [resize,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst (giveLength_cont L).measurable]
  rfl

theorem resize_tight {p : ℕ → ProbabilityMeasure Output}
    (h : IsTightMeasureSet (range fun n => (p n).toMeasure)) :
    IsTightMeasureSet (range fun n => (resize L (p n)).toMeasure) := by
  letI := perimeter_metric
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K,hK,hp⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
  have hk := hK.image (giveLength_cont L)
  refine ⟨giveLength L '' K,hk,?_⟩
  rintro _ ⟨n,rfl⟩
  change (resize L (p n)).toMeasure (giveLength L '' K)ᶜ ≤ ε
  rw [resize,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (giveLength_cont L).measurable hk.isClosed.measurableSet.compl,preimage_compl]
  exact (measure_mono (compl_subset_compl.mpr (subset_preimage_image _ _))).trans (hp _ (mem_range_self n))

theorem resize_limit {p : ℕ → ProbabilityMeasure Output} {μ : ProbabilityMeasure Output}
    (hl : Tendsto p atTop (𝓝 μ)) :
    Tendsto (fun n => resize L (p n)) atTop (𝓝 (resize L μ)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p μ hl (giveLength_cont L)

theorem resize_lift {p : ℕ → ProbabilityMeasure Output} {ν : Ensemble}
    {Q : ProbabilityMeasure H0} (h : Tendsto (fieldLaw ∘ p) atTop (𝓝 Q))
    (hl : Tendsto (fun k => resize L (p k)) atTop (𝓝 ν)) :
    ∃ μ : ProbabilityMeasure Output, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun n => p (s n)) atTop (𝓝 μ) ∧ ν = resize L μ := by
  letI := perimeter_metric
  obtain ⟨μ,s,hs,hm⟩ := exists_limit h
  exact ⟨μ,s,hs,hm,tendsto_nhds_unique (hl.comp hs.tendsto_atTop) (resize_limit L hm)⟩

end Retained

end DiskDet.Sobolev.Change

