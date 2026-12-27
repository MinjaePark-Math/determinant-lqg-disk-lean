import DiskDet.TightEmbedding
import DiskDet.CompactProbability

/-! # Sequential compactness of tight families of probability measures on Polish spaces -/
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 950000
noncomputable section
namespace DiskDet.WeakCompactness

theorem prokhorov {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (p : ℕ → ProbabilityMeasure X)
    (ht : IsTightMeasureSet (range fun n => (p n).toMeasure)) :
    ∃ q : ProbabilityMeasure X, ∃ s : ℕ → ℕ,
      StrictMono s ∧ Tendsto (fun n => p (s n)) atTop (𝓝 q) := by
  letI : Nonempty X := by
    obtain ⟨x,_⟩ := (ae_of_all (p 0).toMeasure (fun _ => True.intro)).exists
    exact ⟨x⟩
  letI := metrizableSpaceMetric X
  have hf := distances_embedding (X := X)
  have hm := measurableSet_range_of_continuous_injective hf.continuous hf.injective
  obtain ⟨q,s,hs,hq⟩ := extract (fun n => push distances hf (p n))
  have ht' : IsTightMeasureSet (range fun n => (p (s n)).toMeasure) :=
    ht.subset (by rintro _ ⟨i,rfl⟩; exact mem_range_self (s i))
  obtain ⟨u,hu⟩ := return_limit hf hm ht' hq
  exact ⟨u,s,hs,hu⟩

end DiskDet.WeakCompactness

