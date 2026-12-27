import DiskDet.PalmFiberNull
import DiskDet.PalmNearRoot
import DiskDet.DiskChange

/-! ## PalmFiberTransfer -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberTransfer : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberTransfer : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberTransfer : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberTransfer : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension
variable (A : SmoothBasis)

theorem chart_transfer {P : Chart → Prop} (hm : MeasurableSet {z | P z})
    (hp : ∀ᵐ x ∂Pstd, ∀ (z : Chart) (p : Triple) (k : ℝ≥0∞), k ≠ 0 →
      (chartCircle z).toMeasure = k • (criticalCircle x : Measure B).map (TripleAction.edge p target) →
      P z) :
    ∀ᵐ z ∂(criticalChart A).toMeasure, P z := by
  apply chart_pull A hm
  have he : Measurable (fun z => readBack (rates 2,z)) :=
    readBack_meas.comp measurable_prodMk_left
  let E := {z | ¬P (readBack (rates 2,z))}
  have hE : MeasurableSet E := (he hm).compl
  let F := E.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hE
  have hu : Measurable (fun x : DiskPair => markTest target F (localCode x.1,x.2)) :=
    (markTest_meas target hf).comp ((measurable_localCode.comp measurable_fst).prodMk measurable_snd)
  rw [ae_iff]
  change endLaw A E = 0
  rw [← setLIntegral_one E,← lintegral_indicator hE,endLaw,left_integral target _ _ hf]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro c
  dsimp only [Pi.zero_apply]
  rw [orderedLocal_test target _ hf,slice_common two_pos,TwoCharge.standard_source]
  unfold markTest at hu
  rw [lintegral_map hu ((record_measurable (criticalJ_meas A)).comp (common_meas 2 c))]
  apply lintegral_eq_zero_of_ae_eq_zero
  have ha := criticalJ_circle A
  rw [TwoCharge.standard_source] at ha
  filter_upwards [hp,ha,circle_spec.2.1] with x hx hd hs
  dsimp only [Pi.zero_apply]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro w
  let y := common 2 c x
  let z : State := ((localCode y,criticalJ A y),cyclic target w)
  have hm' : (finite z.1.2).mass ≠ 0 := by
    haveI := hs.2
    rw [← ENNReal.coe_ne_zero,FiniteMeasure.ennreal_mass,← length_mass]
    change length (criticalJ A (common 2 c x)) univ ≠ 0
    rw [hd c,Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr (multiplier_pos _ _).ne')
      (isOpen_univ.measure_pos _ univ_nonempty).ne'
  change F z = 0
  apply indicator_of_notMem
  intro hn
  apply hn
  refine hx _ z.2 (((finite z.1.2).mass⁻¹ : ℝ≥0) * (multiplier 2 c : ℝ≥0∞))
    (mul_ne_zero (ENNReal.coe_ne_zero.mpr (inv_ne_zero hm'))
      (ENNReal.coe_ne_zero.mpr (multiplier_pos _ _).ne')) ?_
  rw [readBack_circle z (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm')),
    show length z.1.2 = _ from hd c,Measure.map_smul]
  ext1 S _
  simp only [ENNReal.smul_def,Measure.smul_apply,smul_eq_mul,mul_assoc]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberCarrier -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberCarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberCarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberCarrier : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberCarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension
variable (A : SmoothBasis)

theorem chartCircle_meas : Measurable chartCircle := by
  suffices Measurable (fun z => (chartCircle z).toMeasure) from this.subtype_mk
  simp only [chartCircle,ProbabilityMeasure.toMeasure_map]
  exact (Measure.measurable_map rim rim.continuous.measurable).comp
    (measurable_subtype_coe.comp measurable_snd)

def criticalPerimeterLaw := (criticalChart A).map chartCircle_meas.aemeasurable

theorem disk_dimension :
    ∀ᵐ z ∂(criticalChart A).toMeasure, fullMassDimension (chartCircle z).toMeasure = 0 := by
  apply chart_transfer A ((measurable_fullMassDimension.comp chartCircle_meas)
    (measurableSet_singleton 0))
  filter_upwards [critical_dimension] with x hx z p k _ he
  change fullMassDimension (chartCircle z).toMeasure = 0
  rw [he]
  apply le_antisymm _ (zero_le _)
  refine (dimension_mono_of_ac ?_).trans (le_of_eq ((edge_dimension p target _).trans hx))
  intro E hE
  rw [Measure.smul_apply,hE,smul_zero]

theorem critical_perimeter_dimension :
    ∀ᵐ μ ∂(criticalPerimeterLaw A).toMeasure, fullMassDimension μ.toMeasure = 0 := by
  rw [criticalPerimeterLaw,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff chartCircle_meas.aemeasurable
    (measurable_fullMassDimension (measurableSet_singleton 0))).mpr (disk_dimension A)

theorem disk_singular {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (sub_boundary_law ha hb).toMeasure.MutuallySingular (criticalPerimeterLaw A).toMeasure := by
  refine singular_of_fullMassDimension ?_ (sub_boundary_dimension ha hb)
    (critical_perimeter_dimension A)
  exact (ENNReal.ofReal_pos.mpr (by nlinarith : 0 < 1-a^2/4)).ne'

theorem sub_chart_circle {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (radialChart ha hb).map chartCircle_meas.aemeasurable = sub_boundary_law ha hb := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,radialChart,ProbabilityMeasure.coe_mk,
    Measure.map_map chartCircle_meas (unitChart_meas ha hb)]
  change (sub_tilt ha hb).map _ = (sub_tilt ha hb).map (sub_unit ha hb)
  apply congrArg (sub_tilt ha hb).map
  funext x
  apply ProbabilityMeasure.toMeasure_injective
  change ((asRim (sub_unit ha hb x)).map rim.continuous.measurable.aemeasurable).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map,asRim,ProbabilityMeasure.toMeasure_map,
    Measure.map_map rim.continuous.measurable rim.symm.continuous.measurable]
  simp

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberSupport -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberSupport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberSupport : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberSupport : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberSupport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension
variable (A : SmoothBasis)

theorem disk_open {U : Set B} (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ z ∂(criticalChart A).toMeasure, 0 < (chartCircle z).toMeasure U := by
  have hm : Measurable (fun z => (chartCircle z).toMeasure U) :=
    (Measure.measurable_coe ho.measurableSet).comp (measurable_subtype_coe.comp chartCircle_meas)
  apply chart_transfer A (measurableSet_lt measurable_const hm)
  filter_upwards [circle_spec.2.1] with x hx z p k hk he
  haveI := hx.2
  have hv : IsOpen ((TripleAction.edge p target) ⁻¹' U) :=
    ho.preimage (edge_cont continuous_const continuous_const continuous_id)
  have hu := hne.preimage (edgeEquiv p target).surjective
  change 0 < (chartCircle z).toMeasure U
  rw [he,Measure.smul_apply,smul_eq_mul,Measure.map_apply (edge_meas p target) ho.measurableSet]
  exact ENNReal.mul_pos hk (hv.measure_pos _ hu).ne'

theorem disk_support :
    ∀ᵐ z ∂(criticalChart A).toMeasure, (chartCircle z).toMeasure.IsOpenPosMeasure := by
  obtain ⟨b,hbc,hem,hB⟩ := exists_countable_basis B
  have hall : ∀ᵐ z ∂(criticalChart A).toMeasure, ∀ U ∈ b, 0 < (chartCircle z).toMeasure U :=
    (ae_ball_iff hbc).mpr fun U hu =>
      disk_open A (hB.isOpen hu) (Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hu))
  filter_upwards [hall] with z hz
  constructor
  rintro U ho ⟨y,hy⟩
  obtain ⟨V,hv,_,hvu⟩ := hB.exists_subset_of_mem_open hy ho
  exact ((hz V hv).trans_le (measure_mono hvu)).ne'

theorem disk_diffuse : ∀ᵐ z ∂(criticalChart A).toMeasure, NoAtoms z.2.toMeasure := by
  apply chart_transfer A diffuse_meas
  filter_upwards [circle_spec.2.1] with x hx z p k _ he
  haveI := hx.1
  change NoAtoms z.2.toMeasure
  constructor
  intro w
  have h : (chartCircle z).toMeasure {rim w} = 0 := by
    rw [he,Measure.smul_apply,Measure.map_apply (edge_meas p target) (measurableSet_singleton _)]
    have hv : TripleAction.edge p target ⁻¹' {rim w} = {(edgeEquiv p target).symm (rim w)} := by
      ext v
      exact (edgeEquiv p target).apply_eq_iff_eq_symm_apply
    rw [hv,measure_singleton,smul_zero]
  rwa [chartCircle,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply rim.continuous.measurable (measurableSet_singleton _),
    show rim ⁻¹' {rim w} = {w} by ext v;exact rim.injective.eq_iff] at h

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberSub -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberSub : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberSub : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberSub : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberSub : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension
variable (A : SmoothBasis)

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sub_disk_support :
    ∀ᵐ z ∂(radialChart ha hb).toMeasure, (chartCircle z).toMeasure.IsOpenPosMeasure := by
  obtain ⟨b,hbc,hem,hB⟩ := exists_countable_basis B
  have he := sub_unit_eq ha hb
  rw [sub_tilt_equivalent ha hb] at he
  have hall : ∀ᵐ z ∂(radialChart ha hb).toMeasure, ∀ U ∈ b, 0 < (chartCircle z).toMeasure U := by
    apply (ae_ball_iff hbc).mpr
    intro U hU
    have ho := hB.isOpen hU
    have hne := Set.nonempty_iff_ne_empty.mpr (show U ≠ ∅ by rintro rfl; exact hem hU)
    have hm : Measurable (fun z => (chartCircle z).toMeasure U) :=
      (Measure.measurable_coe ho.measurableSet).comp (measurable_subtype_coe.comp chartCircle_meas)
    apply (ae_map_iff (unitChart_meas ha hb).aemeasurable
      (measurableSet_lt measurable_const hm)).mpr
    rw [sub_tilt_equivalent ha hb]
    filter_upwards [he,sub_finite_positive ha hb,sub_positive_open ha hb ho hne] with x hx hp hu
    change 0 < (chartCircle (unitChart ha hb x)).toMeasure U
    rw [chartCircle,ProbabilityMeasure.toMeasure_map]
    change 0 < length (asPerimeter (asRim (sub_unit ha hb x))) U
    rw [rim_length,hx,DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hp.2.1.ne) ?_
    have hc : (sub_limit ha hb x : Measure B) ≪ sub_inserted ha hb x :=
      withDensity_absolutelyContinuous' (measurable_insertion a).ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    exact fun hz => hu.ne' (hc hz)
  filter_upwards [hall] with z hz
  constructor
  rintro U ho ⟨y,hy⟩
  obtain ⟨V,hv,_,hvu⟩ := hB.exists_subset_of_mem_open hy ho
  exact ((hz V hv).trans_le (measure_mono hvu)).ne'

theorem sub_disk_dimension :
    ∀ᵐ z ∂(radialChart ha hb).toMeasure, fullMassDimension (chartCircle z).toMeasure =
      ENNReal.ofReal (1-a^2/4) := by
  have h := sub_boundary_dimension ha hb
  rw [← sub_chart_circle ha hb,ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map chartCircle_meas.aemeasurable h

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberFamily -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberFamily : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberFamily : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberFamily : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberFamily : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

def unitFamily := if h : a < 2 then radialChart ha.1 h else criticalChart A

def lengthFamily := if h : a < 2 then radialJ ha.1 h else criticalJ A

def constantFamily := if h : a < 2 then diskConstant ha.1 h else criticalConstant A

theorem family_positive : 0 < constantFamily A ha := by
  unfold constantFamily
  split
  · exact diskConstant_pos _ _
  · exact criticalConstant_pos _

theorem family_harmonic : ∀ᵐ z ∂(unitFamily A ha).toMeasure, LocalHarmonic z.1 := by
  unfold unitFamily
  split
  · exact chart_harmonic _ _
  · exact (radial_disk_endpoint _).1

theorem family_diffuse : ∀ᵐ z ∂(unitFamily A ha).toMeasure, NoAtoms z.2.toMeasure := by
  unfold unitFamily
  split
  · exact chart_diffuse _ _
  · exact disk_diffuse _

theorem family_law :
    DiskConclusions target a (constantFamily A ha) (unitFamily A ha) (lengthFamily A ha) := by
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    simpa only [constantFamily,unitFamily,lengthFamily,dif_neg (lt_irrefl (2:ℝ))]
      using (radial_disk_endpoint A).2.1
  · simp only [constantFamily,unitFamily,lengthFamily,dif_pos hl]
    exact consequences target ha.1 (radial_marked ha.1 hl)

theorem family_translation :
    TranslationTail.Formula (modesLaw a (unitFamily A ha)).toMeasure
      (MobiusChart.second target) (boundaryCharge a) (ModeChange.speed (boundaryCharge a) a)
      (4/a^2-2) := by
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    rw [unitFamily,dif_neg (lt_irrefl _),show boundaryCharge 2 = 2 by norm_num [boundaryCharge],
      show ModeChange.speed 2 2 = 2 by norm_num [ModeChange.speed],
      show 4 / (2:ℝ)^2 - 2 = -1 by norm_num]
    exact (radial_disk_endpoint _).2.2
  · rw [unitFamily,dif_pos hl,modes_eq]
    exact (sampled_translation ha.1 hl target_primitive).2

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberGeometry -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberGeometry : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberGeometry : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberGeometry : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberGeometry : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem family_geometry : ∀ᵐ z ∂(unitFamily A ha).toMeasure,
    (chartCircle z).toMeasure.IsOpenPosMeasure ∧
      fullMassDimension (chartCircle z).toMeasure = ENNReal.ofReal (1-a^2/4) := by
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    rw [unitFamily,dif_neg (lt_irrefl _),show 1-(2:ℝ)^2/4 = 0 by norm_num,ENNReal.ofReal_zero]
    exact (disk_support A).and (disk_dimension A)
  · rw [unitFamily,dif_pos hl]
    exact (sub_disk_support ha.1 hl).and (sub_disk_dimension ha.1 hl)

def boundaryFamily := (unitFamily A ha).map chartCircle_meas.aemeasurable

theorem family_dimension :
    ∀ᵐ μ ∂(boundaryFamily A ha).toMeasure,
      fullMassDimension μ.toMeasure = ENNReal.ofReal (1-a^2/4) := by
  rw [boundaryFamily,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff chartCircle_meas.aemeasurable
    (measurable_fullMassDimension (measurableSet_singleton _))).mpr ((family_geometry A ha).mono
      fun _ h => h.2)

theorem family_separation {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 2) (hne : a ≠ b) :
    (boundaryFamily A ha).toMeasure.MutuallySingular (boundaryFamily A hb).toMeasure := by
  apply singular_of_fullMassDimension _ (family_dimension A ha) (family_dimension A hb)
  have ha' : 0 ≤ 1-a^2/4 := by nlinarith [ha.1,ha.2]
  have hb' : 0 ≤ 1-b^2/4 := by nlinarith [hb.1,hb.2]
  intro he
  rw [ENNReal.ofReal_eq_ofReal_iff ha' hb'] at he
  rcases lt_or_gt_of_ne hne with h|h <;> nlinarith [ha.1,hb.1]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmFiberUniform -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmFiberUniform : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFiberUniform : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFiberUniform : Nonempty B := ⟨unitMark⟩
local instance probPalmFiberUniform : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

open PerimeterDimension TwoCharge SequenceLaw
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

def quotientFamily (D : SmoothBasis) (p : ℝ) :=
  (perimeterLaw (constantFamily A ha) (2 + 4 / a^2)).bind
    (surfaceLaw target D p a (unitFamily A ha))

theorem family_haar {M : Measure Triple} (hm : DiskHaar target M)
    (B₀ D : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    let L := localLaw B₀ p (boundaryCharge a)
    let μ := quotientFamily A ha D p
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
      SigmaFinite (c⁻¹ • μ) ∧ Uniform L M (change target) (c⁻¹ • μ) (chartOf target) ∧
      ∀ δ, Uniform L M (change target) δ (chartOf target) → δ = c⁻¹ • μ :=
  any_haar_mixture target hm B₀ D hp ha.1 (family_law A ha).2.1

theorem family_criterion {M : Measure Triple} (hm : DiskHaar target M)
    (B₀ D : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    let L := localLaw B₀ p b
    (2 ≤ b ↔ Embedded L M (change target) (chartOf target)) ∧
    (Embedded L M (change target) (chartOf target) ↔ Marked L (change target) (inverseEdge target)) ∧
    (2 ≤ b → ∃ (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 2), boundaryCharge a = b ∧
      0 < constantFamily A ha ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
        SigmaFinite (c⁻¹ • quotientFamily A ha D p) ∧
        Uniform L M (change target) (c⁻¹ • quotientFamily A ha D p) (chartOf target) ∧
        ∀ δ, Uniform L M (change target) δ (chartOf target) →
          δ = c⁻¹ • quotientFamily A ha D p) := by
  obtain ⟨h₁,h₂⟩ := embedding_criterion hm B₀ hp hb
  refine ⟨h₁,h₂,?_⟩
  intro h
  obtain ⟨a,⟨ha,he⟩,_⟩ := (beta_iff b).mpr h
  refine ⟨a,ha,he,family_positive A ha,?_⟩
  subst b
  exact family_haar A ha hm B₀ D hp

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLawDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawDensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawDensity : Nonempty B := ⟨unitMark⟩
local instance probPalmLawDensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change


open Gaussian SequenceLaw Translation ModeChange.TranslationTail
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

def familyModes := modesLaw a (unitFamily A ha)

include ha in
theorem family_speed : 0 ≤ ModeChange.speed (boundaryCharge a) a :=
  div_nonneg (mul_nonneg ha.1.le (charge_positive ha.1).le) (by norm_num)

/-- All degrees, including at the critical endpoint. -/
theorem family_projection (M : ℕ) :
    let q := boundaryCharge a
    let μ := (familyModes A ha).toMeasure
    let s := ModeChange.speed q a
    let r := 4/a^2-2
    let Z := expectedPower (K := 2*M) μ s r
    (∀ v, Integrable (fun w : TranslationTail.State => perimeterPower s r
      (w, v - firstModes (2*M) w.1)) μ) ∧
    Measurable Z ∧ (∀ v, 0 < Z v) ∧
    μ.map (fun w => firstModes (2*M) w.1) =
      (modes q (ModeChange.center q a : Vec (2*M))).withDensity (fun v => ENNReal.ofReal (Z v)) ∧
    ∀ v u, |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * boundaryNorm u := by
  have hq := charge_positive ha.1
  let c : Charges := ⟨boundaryCharge a,boundaryCharge a,a,hq,hq⟩
  exact TranslationTail.Formula.mode_density (a := c) (family_translation A ha)
    target_primitive rfl M (family_speed ha)

theorem family_admissible {c : Charges} (hc : c.β ∈ Ioc (0:ℝ) 2)
    (hr : c.r = boundaryCharge c.β) :
    Admissible (familyModes A hc).toMeasure c (MobiusChart.second target) (4/c.β^2-2) := by
  refine ⟨target_primitive, ?_, ?_⟩
  · unfold rate
    rw [hr]
    exact family_speed hc
  · unfold rate
    rw [hr]
    exact family_translation A hc

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawTail -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLawTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawTail : Nonempty B := ⟨unitMark⟩
local instance probPalmLawTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change


open Gaussian SequenceLaw Translation ModeChange.TranslationTail
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem family_cosh {j M n : ℕ} (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let q := boundaryCharge a
    let μ := (familyModes A ha).toMeasure
    let ξ := fun w => pairing (projection coeff n w) (mode j)
    Integrable (fun w => Real.cosh (ξ w)) μ ∧
    ∀ᵐ w ∂μ, μ[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * ModeChange.speed q a * (3 + |4/a^2-2|)) / q^2) :=
  (family_translation A ha).conditional_cosh (target_primitive.norm'_eq_one (by decide))
    (charge_positive ha.1) (family_speed ha) hjn hMn

theorem family_tail (M : ℕ) :
    let q := boundaryCharge a
    let μ := (familyModes A ha).toMeasure
    let H := fun w => ∑' j, coeff j w • planeMode j
    (∀ᵐ w ∂μ, HasSum (fun j => coeff j w • planeMode j) (H w)) ∧
    Integrable (fun w => ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • planeMode j‖ ^ 2) μ ∧
    ∀ᵐ w ∂μ,
      μ[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * Real.pi * Real.exp (momentCost q (ModeChange.speed q a) (4/a^2-2)) / (M + 1) :=
  (family_translation A ha).conditional_tail (target_primitive.norm'_eq_one (by decide))
    (charge_positive ha.1) (family_speed ha) M

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawLimit -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLawLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmLawLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change


open SequenceLaw ModeChange.TranslationTail
variable (A : SmoothBasis) {β : ℕ → ℝ} (hp : ∀ i, 0 < β i)
  (hs : ∀ i, β i < 2) (ht : Tendsto β atTop (𝓝 2))

include ht in
theorem family_modes_limit :
    Tendsto (fun i => familyModes A (show β i ∈ Ioc (0:ℝ) 2 from ⟨hp i,(hs i).le⟩))
      atTop (𝓝 (familyModes A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from ⟨two_pos,le_rfl⟩))) := by
  have h := modesLaw_limit ht (criticalChart_limit A hp hs ht)
  simp only [nearChart,ignore_center] at h
  simpa only [familyModes,unitFamily,dif_pos (hs _),dif_neg (lt_irrefl (2:ℝ))] using h

include ht in
/-- The actual perimeter expectations converge on compact sets of mode vectors.
No hypothesis of convergence of biased translations is needed. -/
theorem family_Z_limit (M : ℕ) :
    TendstoLocallyUniformly
      (fun i => expectedPower (K := 2*M)
        (familyModes A (show β i ∈ Ioc (0:ℝ) 2 from ⟨hp i,(hs i).le⟩)).toMeasure
        (ModeChange.speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2))
      (expectedPower (familyModes A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from
        ⟨two_pos,le_rfl⟩)).toMeasure 2 (-1)) atTop :=
  critical_density_limit _ M target_primitive hp ht (family_modes_limit A hp hs ht)
    (fun i => family_translation A ⟨hp i,(hs i).le⟩)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawMean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLawMean : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawMean : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawMean : Nonempty B := ⟨unitMark⟩
local instance probPalmLawMean : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change


open SequenceLaw ModeChange.TranslationTail

def planeTail (M : ℕ) (w : TranslationTail.State) :=
  ‖(∑' j, w.1 j • planeMode j) - ∑ j ∈ Finset.range (2*M), w.1 j • planeMode j‖ ^ 2

def expense (a : ℝ) :=
  4 * Real.pi * Real.exp (momentCost (boundaryCharge a) (ModeChange.speed (boundaryCharge a) a)
    (4/a^2-2))

theorem family_tail_mean (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (M : ℕ) :
    ∫⁻ w, ENNReal.ofReal (planeTail M w) ∂(familyModes A ha).toMeasure ≤
      ENNReal.ofReal (expense a / (M + 1)) := by
  let μ := (familyModes A ha).toMeasure
  have hm := (measurable_projection measurable_coeff M).comap_le
  obtain ⟨_,hi,hb⟩ := family_tail A ha M
  have hn (w) : 0 ≤ planeTail M w := sq_nonneg _
  change Integrable (planeTail M) μ at hi
  refine le_trans (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)).symm.le ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_condExp hm]
  refine (integral_mono_ae integrable_condExp (integrable_const (expense a / (M+1))) hb).trans ?_
  simp

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawCut -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmLawCut : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawCut : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawCut : Nonempty B := ⟨unitMark⟩
local instance probPalmLawCut : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change


open SequenceLaw ModeChange.TranslationTail
variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
  (hb : b ∈ Ioc (0:ℝ) 2) (hp : 0 < p) (hq : 0 < q)

def familyCenter :=
  centeredDisk A (parameters hp ha.1) (familyModes A ha).toMeasure

def familyWeight :=
  Change.density A energyDet (MobiusChart.second target) (parameters hp ha.1)
    (parameters hq hb.1) (familyModes A ha).toMeasure (familyModes A hb).toMeasure
    (4/a^2-2) (4/b^2-2)

def familyTilt (i : ℕ × ℕ) :=
  let μ := (familyCenter A ha hp).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (familyWeight A ha hb hp hq i))

theorem family_data :
    Admissible (familyModes A ha).toMeasure (parameters hp ha.1)
      (MobiusChart.second target) (4/a^2-2) :=
  family_admissible A (c := parameters hp ha.1) ha rfl

/-- Change of both charges for the exponential of the energy and boundary mean.
The spectral determinant identity is a separate problem. -/
theorem family_change :
    (∀ i, IsProbabilityMeasure (familyTilt A ha hb hp hq i) ∧
      (familyTilt A ha hb hp hq i).map (cutoffPair A i) =
        (familyCenter A hb hq).toMeasure.map (cutoffPair A i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = familyTilt A ha hb hp hq i) ∧
      Tendsto laws atTop (𝓝 (familyCenter A hb hq)) :=
  Change.change_disk A energyDet_formula (family_data A ha hp) (family_data A hb hq)

theorem family_normalization (i : ℕ × ℕ) :
    (∫⁻ w, familyWeight A ha hb hp hq i w ∂(familyCenter A ha hp).toMeasure) =
      (ENNReal.ofReal (ModeChange.factor (parameters hp ha.1) (parameters hq hb.1)
        i.1 (2*i.2)))⁻¹ := by
  let d := family_data A ha hp
  let e := family_data A hb hq
  let U := diskData A d
  let V := diskData A e
  have hm : Measurable (ratioAt U V (MobiusChart.second target) i) :=
    (measurable_weight (MobiusChart.second target) (parameters hp ha.1) (parameters hq hb.1) (U.harmonic i).measurable_correction
      (V.harmonic i).measurable_correction).ennreal_ofReal
  have h := ((U.harmonic i).transfer (V.harmonic i) target_primitive _ _
    (U.gaussian i) (V.gaussian i) (U.control i) (V.control i)
    (U.mBulk i) (V.mBulk i) (U.lawBulk i) (V.lawBulk i) (U.indep i) (V.indep i)).1
  unfold familyWeight
  rw [Change.density_eq A energyDet_formula d e]
  change (∫⁻ w, (ratioAt U V (MobiusChart.second target) i ∘ Change.extract A i.1 i.2) w
    ∂(sampleLaw p (familyModes A ha).toMeasure).map (centeredSample A)) = _
  rw [lintegral_map (hm.comp (Change.measurable_extract A i.1 i.2)) (measurable_centeredSample A)]
  refine Eq.trans (lintegral_congr_ae ?_) h
  filter_upwards [extract_sample A d i.1 i.2] with z hz
  exact congrArg (ratioAt U V (MobiusChart.second target) i) hz

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
