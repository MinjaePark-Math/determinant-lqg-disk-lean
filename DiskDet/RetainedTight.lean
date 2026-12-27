import DiskDet.CrossRadial
import DiskDet.WeakTight

/-! # Tightness and the first marginal of the unmodified pair -/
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
open Forecast ThreePoint Subcritical SequenceLaw RecoveredModes

def fieldLaw (P : ProbabilityMeasure Output) : ProbabilityMeasure H0 :=
  P.map measurable_fst.aemeasurable

variable {p : ℕ → ProbabilityMeasure Output} {Q : ProbabilityMeasure H0}

theorem tight (h : Tendsto (fieldLaw ∘ p) atTop (𝓝 Q)) :
    IsTightMeasureSet (range fun n => (p n).toMeasure) := by
  letI : CompactSpace (ProbabilityMeasure Boundary) := WeakCompactness.probability_compact
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K,hK,hp⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (WeakCompactness.tight_sequence h) ε hε
  refine ⟨K ×ˢ (univ : Set (ProbabilityMeasure Boundary)),hK.prod isCompact_univ,?_⟩
  rintro _ ⟨n,rfl⟩
  have he := hp _ (mem_range_self n)
  simp only [Function.comp_apply,fieldLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl] at he
  refine le_trans (measure_mono ?_) he
  intro z hz hk
  exact hz ⟨hk,mem_univ _⟩

theorem exists_limit (h : Tendsto (fieldLaw ∘ p) atTop (𝓝 Q)) :
    ∃ μ, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun n => p (s n)) atTop (𝓝 μ) := by
  letI : CompactSpace (ProbabilityMeasure Boundary) := WeakCompactness.probability_compact
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI := inferInstanceAs (PolishSpace (H0 × ProbabilityMeasure Boundary))
  exact WeakCompactness.prokhorov p (tight h)

theorem first_limit (h : Tendsto (fieldLaw ∘ p) atTop (𝓝 Q))
    {μ : ProbabilityMeasure Output} (hl : Tendsto p atTop (𝓝 μ)) :
    fieldLaw μ = Q :=
  tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p μ hl
    continuous_fst) h

end Retained

end DiskDet.Sobolev.Change

