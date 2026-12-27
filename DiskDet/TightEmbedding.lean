import DiskDet.CountableCube
import Mathlib.MeasureTheory.Measure.Tight

/-! # Tightness keeps weak limits inside a metrizable embedding -/
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 950000
noncomputable section
namespace DiskDet.WeakCompactness

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

def push (f : X → Cube) (hf : IsEmbedding f) (p : ProbabilityMeasure X) :=
  p.map hf.continuous.measurable.aemeasurable

omit [Nonempty X] in
theorem stays {f : X → Cube} (hf : IsEmbedding f)
    {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure Cube}
    (ht : IsTightMeasureSet (range fun n => (p n).toMeasure))
    (hc : Tendsto (fun n => push f hf (p n)) atTop (𝓝 q)) :
    ∀ᵐ y ∂q.toMeasure, y ∈ range f := by
  rw [ae_iff]
  apply le_antisymm _ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  obtain ⟨K,hK,hp⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε
    (by exact_mod_cast hε)
  have ho := (hK.image hf.continuous).isClosed.isOpen_compl
  apply le_trans (measure_mono (compl_subset_compl.mpr (image_subset_range f K)))
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc ho).trans
  have hb : (fun n => (push f hf (p n)).toMeasure (f '' K)ᶜ) ≤ᶠ[atTop]
      (fun _ => (ε:ℝ≥0∞)) := by
    apply Eventually.of_forall
    intro n
    change (push f hf (p n)).toMeasure (f '' K)ᶜ ≤ _
    rw [push,ProbabilityMeasure.toMeasure_map,Measure.map_apply hf.continuous.measurable
      ho.measurableSet,preimage_compl,hf.injective.preimage_image]
    exact hp _ (mem_range_self n)
  simpa using liminf_le_liminf hb

theorem return_limit {f : X → Cube} (hf : IsEmbedding f) (hm : MeasurableSet (range f))
    {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure Cube}
    (ht : IsTightMeasureSet (range fun n => (p n).toMeasure))
    (hc : Tendsto (fun n => push f hf (p n)) atTop (𝓝 q)) :
    ∃ μ : ProbabilityMeasure X, Tendsto p atTop (𝓝 μ) := by
  let E := hf.measurableEmbedding hm
  let μ := q.map E.measurable_invFun.aemeasurable
  refine ⟨μ,open_test ?_⟩
  intro G hG
  obtain ⟨V,hV,rfl⟩ := hf.toIsInducing.isOpen_iff.mp hG
  have he : μ.toMeasure (f ⁻¹' V) = q.toMeasure V := by
    unfold μ
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      E.measurable_invFun (hV.preimage hf.continuous).measurableSet]
    apply measure_congr
    filter_upwards [stays hf ht hc] with y hy
    obtain ⟨x,rfl⟩ := hy
    change (f (E.invFun (f x)) ∈ V) = (f x ∈ V)
    rw [E.leftInverse_invFun x]
  rw [he]
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hc hV
  simp only [push,ProbabilityMeasure.toMeasure_map,Measure.map_apply hf.continuous.measurable
    hV.measurableSet] at h
  exact h

end DiskDet.WeakCompactness

