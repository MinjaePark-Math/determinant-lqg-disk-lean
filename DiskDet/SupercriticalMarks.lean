import DiskDet.SupercriticalChart

/-! # Forgetting the two initial marks of a supercritical disk

The input can be in any embedding. The comparison uses only its law after
choosing the critical three-point representative. It does not require that
either initial mark be independent of the critical field.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section
namespace DiskDet.TripleAction.ExtraField
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical UniformEmbedding
open Palm.MarkLimit.Block
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

abbrev TwoMarked := Chart × Boundary × Boundary

def doubleDraw : Kernel Chart (Boundary × Boundary) :=
  (draw.prod draw).comap (fun z => asPerimeter z.2)
    ((show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      measurable_snd)

instance doubleDraw_markov : IsMarkovKernel doubleDraw := by unfold doubleDraw; infer_instance

def attachTwo (ν : ProbabilityMeasure Chart) : ProbabilityMeasure TwoMarked :=
  ⟨ν.toMeasure ⊗ₘ doubleDraw,⟨by rw [Measure.compProd_apply_univ,measure_univ]⟩⟩

def forgetTwo (ρ : ProbabilityMeasure TwoMarked) : ProbabilityMeasure Chart :=
  ρ.map measurable_fst.aemeasurable

theorem forgetTwo_attach (ν : ProbabilityMeasure Chart) : forgetTwo (attachTwo ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.fst_compProd _ doubleDraw

variable (A : SmoothBasis)

theorem noise_unit (ν : ProbabilityMeasure Chart) :
    noise A 1 ν = combined A localCode ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [noise,combined,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_prod]
  conv_rhs =>
    rw [← Measure.prod_swap,Measure.map_map (continuous_combine _).measurable measurable_swap]
  congr 1
  funext z
  simp only [Function.comp_apply,add,combine,one_smul,Prod.fst_swap,Prod.snd_swap,add_comm]

def keepTwo (d : ℝ) (z : TwoMarked × H0) : TwoMarked := (add d (z.1.1,z.2),z.1.2)

theorem keepTwo_meas (d : ℝ) : Measurable (keepTwo d) :=
  ((add_meas d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

def withExtraField (q : ℝ) (ρ : ProbabilityMeasure TwoMarked) :=
  (ρ.prod (gaussianLaw A.e)).map (keepTwo_meas (Real.sqrt (4-q^2)/q)).aemeasurable

theorem forgetTwo_noise (q : ℝ) (ρ : ProbabilityMeasure TwoMarked) :
    forgetTwo (withExtraField A q ρ) = noise A (Real.sqrt (4-q^2)/q) (forgetTwo ρ) := by
  have he := Measure.map_prod_map ρ.toMeasure (gaussianLaw A.e).toMeasure
    measurable_fst measurable_id
  rw [Measure.map_id] at he
  apply ProbabilityMeasure.toMeasure_injective
  simp only [forgetTwo,withExtraField,noise,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map measurable_fst (keepTwo_meas _),he,
    Measure.map_map (add_meas _) (measurable_fst.prodMap measurable_id)]
  rfl

/-- The critical representative can be identified before doing any
supercritical calculation, even if the original marks are dependent. -/
theorem forget_then_select (ρ : ProbabilityMeasure TwoMarked) (ν : ProbabilityMeasure Chart)
    (hρ : representative target (weyl_meas target) 2 (forgetTwo ρ) = combined A localCode ν)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    (selected target (weyl_meas target)
      (disksAt 2 (forgetTwo (withExtraField A q ρ))) L).toMeasure = fullAt A q 2 L ν := by
  rw [forgetTwo_noise,selected_all target (weyl_meas target) (weyl_constants target)
    two_pos _ L hl,representative_noise target A two_pos,hρ,← noise_unit,
    rotate_noise A hq hq',noise_at_length]

/-- Two iid marks from the constructed critical disk. Add an independent
field, forget the two marks and choose three new ones at perimeter L. -/
theorem supercritical_two_marks {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) {L : ℝ} (hl : 0 < L) :
    let h : (2:ℝ) ∈ Ioc (0:ℝ) 2 := ⟨two_pos,le_rfl⟩
    let ρ := attachTwo (combined A localCode (unitFamily A h))
    (selected target (weyl_meas target)
      (disksAt 2 (forgetTwo (withExtraField A q ρ))) L).toMeasure =
      (qDisk A (globalFamily A h) q 2 L.toNNReal).toMeasure.map Palm.localPair := by
  intro h ρ
  rw [family_local A h q hl]
  apply forget_then_select A ρ _ _ hq hq' hl
  rw [show ρ = attachTwo _ from rfl,forgetTwo_attach,← noise_unit,representative_noise target A two_pos,
    family_resampling A h]

end DiskDet.TripleAction.ExtraField
