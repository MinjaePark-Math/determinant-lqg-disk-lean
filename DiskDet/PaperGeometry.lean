import DiskDet.StripMovingMarkedEmbedding

/-! Boundary support, dimension and mutual singularity in the selected chart. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Paper
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge Sobolev.Change
open Palm.MarkLimit.Block
open Strip.Radius.Fixed.Reconstruct.Moving (harmonicFamily paperConstant paperLength
  paperConstant_pos paperLength_meas harmonic_part marked_embedding uniform_embedding)
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

open PerimeterDimension

def boundary := (harmonicFamily A ha).map chartCircle_meas.aemeasurable

theorem boundary_eq : boundary A ha = boundaryFamily A ha := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [boundary,ProbabilityMeasure.toMeasure_map,harmonicFamily,centered,
    ProbabilityMeasure.toMeasure_map,Measure.map_map chartCircle_meas
      (centerShift_cont _ _).measurable]
  rfl

theorem geometry : ∀ᵐ z ∂(harmonicFamily A ha).toMeasure,
    (chartCircle z).toMeasure.IsOpenPosMeasure ∧
      fullMassDimension (chartCircle z).toMeasure = ENNReal.ofReal (1-a^2/4) ∧
        NoAtoms z.2.toMeasure := by
  rw [harmonicFamily,centered,ProbabilityMeasure.toMeasure_map]
  let k := Semicircle.stretch a 0
  let e : NearCritical.Chart ≃ᵐ NearCritical.Chart :=
    { toFun := centerShift a k
      invFun := fun z => (z.1 + (2 / a * Real.log k) • localCode oneImage,z.2)
      left_inv := by intro z; simp [centerShift]
      right_inv := by intro z; simp [centerShift]
      measurable_toFun := (centerShift_cont _ _).measurable
      measurable_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd |>.measurable }
  rw [show centerShift a (Semicircle.stretch a 0) = e from rfl, e.measurableEmbedding.ae_map_iff]
  filter_upwards [family_geometry A ha,family_diffuse A ha] with z hz hn
  exact ⟨hz.1,hz.2,hn⟩

theorem dimension : ∀ᵐ μ ∂(boundary A ha).toMeasure,
    fullMassDimension μ.toMeasure = ENNReal.ofReal (1-a^2/4) := by
  rw [boundary_eq]
  exact family_dimension A ha

theorem separation {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 2) (hne : a ≠ b) :
    (boundary A ha).toMeasure.MutuallySingular (boundary A hb).toMeasure := by
  rw [boundary_eq,boundary_eq]
  exact family_separation A ha hb hne

open Palm.MarkLimit ModeChange.TranslationTail

/-- Divide the observed boundary measure by the given positive perimeter.
The resulting law is independent of the bulk charge and perimeter. -/
theorem normalized_boundary {L : ℝ≥0} (hl : 0 < L) (q : ℝ) :
    (qDisk A (Semicircle.adjustedFamily A ha) q a L).toMeasure.map
      (boundaryRecord ∘ background 2 L⁻¹) = (boundary A ha).toMeasure := by
  let f := boundaryRecord ∘ background 2 L⁻¹
  have hf : Measurable f := boundaryRecord_meas.comp (background_continuous 2 L⁻¹).measurable
  change (qDisk A (Semicircle.adjustedFamily A ha) q a L).toMeasure.map f = _
  rw [boundary_eq,Semicircle.adjusted_disk,Measure.map_map hf (Semicircle.translate_meas a),
    show f ∘ Semicircle.translateField a = f from rfl,diskPairLaw,qDisk,jointLaw,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hf (continuous_addGaussian _).measurable]
  change (((scaled (globalFamily A ha) a L).toMeasure.prod (gaussianLaw A.e).toMeasure).map
    (f ∘ Prod.fst)) = _
  rw [← Measure.map_map hf measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul,scaled,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hf (background_continuous a L).measurable,
    globalFamily,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (hf.comp (background_continuous a L).measurable)
      recoverChart_meas,boundaryFamily,ProbabilityMeasure.toMeasure_map]
  congr 1
  funext x
  have he : dilate L⁻¹ (dilate L (asPerimeter x.2)) = asPerimeter x.2 :=
    inv_smul_smul₀ hl.ne' x.2.toFiniteMeasure
  simp only [f,Function.comp_apply,boundaryRecord,background,recoverChart,he,chartCircle]
  have hu : restore (asPerimeter x.2) = x.2 := restore_unit _
  exact congrArg (fun v : ProbabilityMeasure BoundaryPoint =>
    v.map rim.continuous.measurable.aemeasurable) hu

/-- Corollary 4.4. The joint limit in Semicircle.adjusted_fixed is a standard
disk exactly on the standard charge curve. The criterion only needs the
target bulk charge and the retained boundary parameter. -/
theorem standard_limit {L : ℝ≥0} (hl : 0 < L) (q : ℝ) :
    (∃ b : ℝ, ∃ hb : b ∈ Ioc (0:ℝ) 2, boundaryCharge b = max q 2 ∧
      qDisk A (Semicircle.adjustedFamily A ha) q a L =
        qDisk A (Semicircle.adjustedFamily A hb) q b L) ↔
      max q 2 = boundaryCharge a := by
  constructor
  · rintro ⟨b,hb,hq,he⟩
    by_cases hab : a = b
    · rw [hab,hq]
    have hs := separation A ha hb hab
    rw [← normalized_boundary A ha hl q,he,normalized_boundary A hb hl q] at hs
    have h := hs.measure_compl_nullSet
    rw [prob_compl_eq_one_sub hs.measurableSet_nullSet,hs.measure_nullSet,tsub_zero] at h
    exact (one_ne_zero h).elim
  · intro h
    exact ⟨a,ha,h.symm,rfl⟩

end DiskDet.TripleAction.Paper
