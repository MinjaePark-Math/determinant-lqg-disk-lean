import DiskDet.MarkedKernel
import DiskDet.DiskDimension

/-! Ordered marking of the explicit subcritical three-insertion law. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev Sobolev.Change ThreePoint RadialDimension
open Sobolev.Chart.Barrier Sobolev.Chart.Barrier.Shift
attribute [local instance] ModeChange.TranslationTail.boundarySecondCountable
  ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

theorem diffuse_unit_meas :
    MeasurableSet {v : ProbabilityMeasure BoundaryPoint | NoAtoms v.toMeasure} := by
  let T := {p : BoundaryPoint × BoundaryPoint | p.1 = p.2}
  have ht : MeasurableSet T := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hm : Measurable (fun v : ProbabilityMeasure BoundaryPoint =>
      v.toMeasure.prod v.toMeasure) :=
    ProbabilityMeasure.measurable_fun_prod.comp (measurable_id.prodMk measurable_id)
  convert ((Measure.measurable_coe ht).comp hm) (measurableSet_singleton 0) using 1
  ext v
  simp only [mem_setOf_eq,ChartLimit.noAtoms_iff_two_marks,ae_iff,not_not,mem_preimage,
    Function.comp_apply,mem_singleton_iff,T]

variable {β : ℝ} (h : β ∈ Ioo (0:ℝ) 2)

theorem unitLaw_diffuse : ∀ᵐ ν ∂unitLaw h, NoAtoms ν.toMeasure := by
  rw [unitLaw,← sampled h,Measure.map_map measurable_snd (draw_meas h)]
  apply (ae_map_iff (measurable_snd.comp (draw_meas h)).aemeasurable diffuse_unit_meas).mpr
  obtain ⟨s,hs,hl⟩ := circle_subseq h
  have hn := no_atoms_of_weak_limit h.1 h.2 hs.tendsto_atTop hl
  filter_upwards [sample_length h,(source_ac h).ae_le hn] with x hx ha
  change NoAtoms (draw h x).2.toMeasure
  rw [hx]
  constructor
  intro z
  rw [Measure.map_apply rim_meas (measurableSet_singleton _),
    show rim ⁻¹' {z} = {unRim z} by
      ext w
      exact RadialDimension.rimEquiv.toEquiv.apply_eq_iff_eq_symm_apply,
    unit,Measure.smul_apply,smul_eq_mul]
  have he := (Insert.equivalent β (circle h x)).1 (ha.measure_singleton (unRim z))
  rw [he,mul_zero]

theorem dilate_embedding {L : ℝ≥0} (hL : 0 < L) : MeasurableEmbedding (dilate L) := by
  let e : Perimeter ≃ᵐ Perimeter := {
    toFun := dilate L
    invFun := dilate L⁻¹
    left_inv := fun v => inv_smul_smul₀ hL.ne' (show FiniteMeasure BoundaryPoint from v)
    right_inv := fun v => smul_inv_smul₀ hL.ne' (show FiniteMeasure BoundaryPoint from v)
    measurable_toFun := (continuous_dilate _).measurable
    measurable_invFun := (continuous_dilate _).measurable }
  exact e.measurableEmbedding

theorem radial_diffuse (A : SmoothBasis) (p : ℝ) {L : ℝ≥0} (hL : 0 < L) :
    diffuse (qDisk A (ensemble h) p β L).toMeasure := by
  have hm : MeasurePreserving Prod.snd (qDisk A (ensemble h) p β L).toMeasure
      ((unitLaw h).map (dilate L ∘ toPerimeter)) := by
    constructor
    · exact measurable_snd
    rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
      Measure.map_map measurable_snd (continuous_addGaussian p).measurable]
    change ((scaled (ensemble h) β L).toMeasure.prod (gaussianLaw A.e).toMeasure).map
      (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
      scaled,ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_snd
        (background_continuous β L).measurable,ensemble,ProbabilityMeasure.coe_mk,
      Measure.map_map (measurable_snd.comp (background_continuous β L).measurable) (sample_meas h),
      unitLaw,← sampled h,Measure.map_map measurable_snd (draw_meas h),
      Measure.map_map ((continuous_dilate L).measurable.comp embed.measurable)
        (measurable_snd.comp (draw_meas h))]
    rfl
  apply hm.quasiMeasurePreserving.ae (p := fun ν => NoAtoms (underlying ν) ∧ underlying ν ≠ 0)
  apply ((dilate_embedding hL).comp embed).ae_map_iff.mpr
  filter_upwards [unitLaw_diffuse h] with ν hν
  change NoAtoms ((L : ℝ≥0∞) • ν.toMeasure) ∧ (L : ℝ≥0∞) • ν.toMeasure ≠ 0
  constructor
  · exact ⟨fun z => by simp [hν.measure_singleton]⟩
  · apply Measure.measure_univ_ne_zero.mp
    simp [hL.ne']

/-- At every positive perimeter the three draws are almost surely distinct.
The bulk charge does not enter this assertion. -/
theorem radial_marks (A : SmoothBasis) (p : ℝ) {L : ℝ≥0} (hL : 0 < L) :
    let μ := (qDisk A (ensemble h) p β L).toMeasure ⊗ₘ markKernel
    IsProbabilityMeasure μ ∧ ∀ᵐ v ∂μ, good v.2 := by
  have hd := radial_diffuse h A p hL
  refine ⟨marked_probability _ hd, ?_⟩
  apply Measure.ae_compProd_of_ae_ae (measurable_snd good_meas)
  filter_upwards [hd] with z hz
  letI := hz.1
  letI := rimLength_diffuse z.2
  exact iid_good _ ((Measure.map_ne_zero_iff rimEquiv.measurable.aemeasurable).mpr hz.2)

end DiskDet.MarkedChart
