import DiskDet.RetainedLaw
import DiskDet.InsertedCircle

/-! # Full support on the unit circumference under the bias -/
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

open ThreePoint TopologicalSpace Metric Subcritical

theorem draw_full {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ x ∂ThreePoint.source h, (draw h x).2.toMeasure.IsOpenPosMeasure := by
  obtain ⟨s,hs,hl⟩ := circle_subseq h
  have hn := no_atoms_of_weak_limit h.1 h.2 hs.tendsto_atTop hl
  filter_upwards [sample_length h,(source_ac h).ae_le (circle_support h),
    (source_ac h).ae_le hn,(source_ac h).ae_le (circle_perimeter h)] with x hx hf ha hp
  let μ : Measure UniformEmbedding.Boundary := circle h x
  letI : NoAtoms μ := ha
  letI : IsFiniteMeasure (Insert.rawLength β μ) := ⟨hp.2⟩
  have he : (unit (Insert.rawLength β μ)).support = univ :=
    (unit_support _).trans (Insert.length_properties β μ hf inferInstance).2.2.1
  constructor
  rintro U ho ⟨z,hz⟩
  let y : UniformEmbedding.Boundary := ⟨z.val,mem_sphere_zero_iff_norm.mp z.property⟩
  have hy : y ∈ (unit (Insert.rawLength β μ)).support := by rw [he]; exact mem_univ _
  rw [hx,Measure.map_apply rim_meas ho.measurableSet]
  exact ((Measure.mem_support_iff_forall y).mp hy _
    ((ho.preimage (show Continuous rim from continuous_subtype_val.subtype_mk _)).mem_nhds
      (show rim y ∈ U from hz))).ne'

theorem full_meas {X : Type} [MeasurableSpace X] {ν : X → Measure Rim} (h : Measurable ν) :
    MeasurableSet {x | (ν x).IsOpenPosMeasure} := by
  obtain ⟨b,hb,hem,hB⟩ := exists_countable_basis Rim
  have he : {x | (ν x).IsOpenPosMeasure} = ⋂ U ∈ b, {x | ν x U ≠ 0} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro hx U hu
      letI : (ν x).IsOpenPosMeasure := hx
      exact ((hB.isOpen hu).measure_pos (ν x)
        (nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hu))).ne'
    · intro hx
      constructor
      rintro V hV ⟨y,hy⟩
      obtain ⟨U,hu,_,hsub⟩ := hB.exists_subset_of_mem_open hy hV
      exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hx U hu)) (measure_mono hsub)).ne'
  rw [he]
  apply MeasurableSet.biInter hb
  intro U hu
  exact (((Measure.measurable_coe (hB.isOpen hu).measurableSet).comp h) (measurableSet_singleton 0)).compl

theorem radial_full {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ w ∂(radialRecord h).toMeasure, w.2.toMeasure.IsOpenPosMeasure := by
  rw [← sampled h]
  exact (ae_map_iff (draw_meas h).aemeasurable (full_meas
    (ν := fun w : Record => w.2.toMeasure) (measurable_subtype_coe.comp measurable_snd))).mpr (draw_full h)

theorem sample_full {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2) (q : ℝ) :
    ∀ᵐ z ∂sampleLaw q (radialRecord h).toMeasure, (z.2.2 : Measure Rim).IsOpenPosMeasure := by
  unfold sampleLaw
  exact Measure.quasiMeasurePreserving_snd.ae (radial_full h)

end Retained

end DiskDet.Sobolev.Change

