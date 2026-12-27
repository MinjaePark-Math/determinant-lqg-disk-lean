import DiskDet.PalmLawIdentify

/-! ## PalmLawObserve -/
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
local instance bCountPalmLawObserve : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawObserve : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawObserve : Nonempty B := ⟨unitMark⟩
local instance probPalmLawObserve : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def diskPairLaw (p : ℝ) (L : ℝ≥0) := qDisk A (globalFamily A ha) p a L

def diskRead := eraseMode A ∘ (Prod.fst : DiskPair → H0)

theorem diskRead_meas : Measurable (diskRead A) := (erase_meas A).comp measurable_fst

def diskWeight (i : ℕ × ℕ) := familyWeight A ha hb hp hq i ∘ diskRead A

theorem familyWeight_meas (i : ℕ × ℕ) : Measurable (familyWeight A ha hb hp hq i) := by
  let d := family_data A ha hp
  let e := family_data A hb hq
  unfold familyWeight
  rw [Change.density_eq A energyDet_formula d e]
  exact (measurable_weight (MobiusChart.second target) (parameters hp ha.1) (parameters hq hb.1)
    (harmonicHead d i.2).measurable_correction
    (harmonicHead e i.2).measurable_correction).ennreal_ofReal.comp
      (Change.measurable_extract A i.1 i.2)

theorem diskWeight_meas (i : ℕ × ℕ) : Measurable (diskWeight A ha hb hp hq i) :=
  (familyWeight_meas A ha hb hp hq i).comp (diskRead_meas A)

def diskTilt (L : ℝ≥0) (i : ℕ × ℕ) :=
  let μ := (diskPairLaw A ha p L).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (diskWeight A ha hb hp hq i))

theorem disk_factor (L : ℝ≥0) (i : ℕ × ℕ) :
    (∫⁻ z, diskWeight A ha hb hp hq i z ∂(diskPairLaw A ha p L).toMeasure) =
      (ENNReal.ofReal (ModeChange.factor (parameters hp ha.1) (parameters hq hb.1)
        i.1 (2*i.2)))⁻¹ := by
  rw [← family_normalization A ha hb hp hq i,← family_identification A ha hp L]
  exact (lintegral_map (μ := (diskPairLaw A ha p L).toMeasure) (familyWeight_meas A ha hb hp hq i) (diskRead_meas A)).symm

theorem diskTilt_map (L : ℝ≥0) (i : ℕ × ℕ) :
    (diskTilt A ha hb hp hq L i).map (diskRead A) = familyTilt A ha hb hp hq i := by
  have hf := familyWeight_meas A ha hb hp hq i
  let μ := (diskPairLaw A ha p L).toMeasure
  have he : (familyCenter A ha hp).toMeasure = μ.map (diskRead A) :=
    (family_identification A ha hp L).symm
  unfold familyTilt
  rw [he]
  unfold DiskDet.Boundary.normalize
  rw [map_density_comp μ (diskRead_meas A) (hf.div_const _)]
  rw [lintegral_map hf (diskRead_meas A)]
  rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawPair -/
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
local instance bCountPalmLawPair : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawPair : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawPair : Nonempty B := ⟨unitMark⟩
local instance probPalmLawPair : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def diskHeads (i : ℕ × ℕ) := cutoffPair A i ∘ diskRead A

theorem cutoffPair_meas (i : ℕ × ℕ) : Measurable (cutoffPair A i) := by
  have hr : Measurable (Change.sumPair (n := i.1) (k := 2*i.2) A) := by
    unfold Change.sumPair
    fun_prop
  exact hr.comp (Change.measurable_extract _ _ _)

theorem diskTilt_prob (L : ℝ≥0) (i : ℕ × ℕ) :
    IsProbabilityMeasure (diskTilt A ha hb hp hq L i) := by
  apply DiskDet.Boundary.normalize_isProbability _ (diskWeight_meas A ha hb hp hq i)
  · rw [disk_factor]
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  · rw [disk_factor]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (ModeChange.factor_pos _ _ _ _)).ne'

theorem diskTilt_heads (L K : ℝ≥0) (i : ℕ × ℕ) :
    (diskTilt A ha hb hp hq L i).map (diskHeads A i) =
    (diskPairLaw A hb q K).toMeasure.map (diskHeads A i) := by
  have he : (diskPairLaw A hb q K).toMeasure.map (diskRead A) =
    (familyCenter A hb hq).toMeasure := family_identification A hb hq K
  unfold diskHeads
  rw [← Measure.map_map (cutoffPair_meas A i) (diskRead_meas A),
    ← Measure.map_map (cutoffPair_meas A i) (diskRead_meas A),diskTilt_map,he]
  exact ((family_change A ha hb hp hq).1 i).2

/-- Exponential energy, mark and perimeter factors applied jointly to the
disk and its perimeter record. Only the centered field enters the weak limit. -/
theorem diskTilt_passage (L K : ℝ≥0) :
    (∀ i, IsProbabilityMeasure (diskTilt A ha hb hp hq L i) ∧
      (diskTilt A ha hb hp hq L i).map (diskHeads A i) =
        (diskPairLaw A hb q K).toMeasure.map (diskHeads A i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = (diskTilt A ha hb hp hq L i).map (diskRead A)) ∧
      Tendsto laws atTop (𝓝 ((diskPairLaw A hb q K).map (diskRead_meas A).aemeasurable)) := by
  have he : (diskPairLaw A hb q K).map (diskRead_meas A).aemeasurable =
      familyCenter A hb hq := ProbabilityMeasure.toMeasure_injective (family_identification A hb hq K)
  obtain ⟨laws,hl,ht⟩ := (family_change A ha hb hp hq).2
  rw [he]
  exact ⟨fun i => ⟨diskTilt_prob A ha hb hp hq L i,diskTilt_heads A ha hb hp hq L K i⟩,
    laws,fun i => (hl i).trans (diskTilt_map A ha hb hp hq L i).symm,ht⟩

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawSeparate -/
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
local instance bCountPalmLawSeparate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawSeparate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawSeparate : Nonempty B := ⟨unitMark⟩
local instance probPalmLawSeparate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def boundaryRecord (z : DiskPair) : ProbabilityMeasure B :=
  (restore z.2).map rim.continuous.measurable.aemeasurable

theorem boundaryRecord_meas : Measurable boundaryRecord :=
  chartCircle_meas.comp ((measurable_const (a := (0 : LocalDual))).prodMk
    (restore_cont.measurable.comp measurable_snd))

theorem disk_boundary (p : ℝ) :
    (diskPairLaw A ha p 1).toMeasure.map boundaryRecord = (boundaryFamily A ha).toMeasure := by
  rw [diskPairLaw,qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map boundaryRecord_meas (continuous_addGaussian _).measurable]
  change (((scaled (globalFamily A ha) a 1).toMeasure.prod (gaussianLaw A.e).toMeasure).map
    (boundaryRecord ∘ Prod.fst)) = _
  rw [← Measure.map_map boundaryRecord_meas measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul,scaled,ProbabilityMeasure.toMeasure_map,
    Measure.map_map boundaryRecord_meas (background_continuous a 1).measurable,
    globalFamily,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (boundaryRecord_meas.comp (background_continuous a 1).measurable)
      recoverChart_meas,boundaryFamily,ProbabilityMeasure.toMeasure_map]
  congr 1
  funext x
  have he : dilate 1 (asPerimeter x.2) = asPerimeter x.2 := one_smul ℝ≥0 x.2.toFiniteMeasure
  simp only [Function.comp_apply,boundaryRecord,background,recoverChart,he,chartCircle]
  have hu : restore (asPerimeter x.2) = x.2 := restore_unit _
  exact congrArg (fun v : ProbabilityMeasure BoundaryPoint =>
    v.map rim.continuous.measurable.aemeasurable) hu

theorem pull_singular {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f : X → Y} (hf : Measurable f)
    (hs : (μ.map f).MutuallySingular (ν.map f)) : μ.MutuallySingular ν := by
  refine ⟨f ⁻¹' hs.nullSet,hf hs.measurableSet_nullSet,
    Measure.preimage_null_of_map_null hf.aemeasurable hs.measure_nullSet,?_⟩
  exact Measure.preimage_null_of_map_null hf.aemeasurable hs.measure_compl_nullSet

theorem disk_boundary_separation (p q : ℝ) (hne : a ≠ b) :
    (diskPairLaw A ha p 1).toMeasure.MutuallySingular (diskPairLaw A hb q 1).toMeasure := by
  apply pull_singular boundaryRecord_meas
  rw [disk_boundary,disk_boundary]
  exact family_separation A ha hb hne

theorem tilted_separation (hne : a ≠ b) (i : ℕ × ℕ) :
    (diskTilt A ha hb hp hq 1 i).MutuallySingular (diskPairLaw A hb q 1).toMeasure :=
  (disk_boundary_separation A ha hb p q hne).mono_ac
    (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawBulk -/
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
local instance bCountPalmLawBulk : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawBulk : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawBulk : Nonempty B := ⟨unitMark⟩
local instance probPalmLawBulk : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def bulkRecord (z : DiskPair) := (coordinates A (diskRead A z)).1.1

theorem bulkRecord_meas : Measurable (bulkRecord A) :=
  ((measurable_coordinates A).comp (diskRead_meas A)).fst.fst

theorem bulk_record_law (L : ℝ≥0) (hp : 0 < p) :
    (diskPairLaw A ha p L).toMeasure.map (bulkRecord A) = SequenceLaw.source p := by
  let F := fun w => (coordinates A w).1.1
  have hf : Measurable F := (measurable_coordinates A).fst.fst
  have he : (diskPairLaw A ha p L).toMeasure.map (diskRead A) =
    (familyCenter A ha hp).toMeasure := family_identification A ha hp L
  change (diskPairLaw A ha p L).toMeasure.map (F ∘ diskRead A) = _
  rw [← Measure.map_map hf (diskRead_meas A),he]
  let μ := (familyModes A ha).toMeasure
  change ((sampleLaw p μ).map (centeredSample A)).map F = _
  have hu : F ∘ centeredSample A =ᵐ[sampleLaw p μ] Prod.fst := by
    unfold sampleLaw
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae A hp),
      Measure.quasiMeasurePreserving_snd.ae (family_data A ha hp).converges] with z hx hy
    have hw := coordinates_series A z.1 z.2.1 0 hx hy.summable
    rw [zero_smul,add_zero,hy.tsum_eq] at hw
    simp only [Function.comp_apply,F,centeredSample,hw]
  rw [Measure.map_map hf (measurable_centeredSample A),Measure.map_congr hu,
    sampleLaw,Measure.map_fst_prod]
  exact (congrArg (fun t : ℝ≥0∞ => t • SequenceLaw.source p)
    (inferInstance : IsProbabilityMeasure μ).measure_univ).trans (one_smul _ _)

include hp hq in
theorem disk_bulk_separation (L K : ℝ≥0) (hne : p ≠ q) :
    (diskPairLaw A ha p L).toMeasure.MutuallySingular (diskPairLaw A hb q K).toMeasure := by
  apply pull_singular (bulkRecord_meas A)
  rw [bulk_record_law A ha L hp,bulk_record_law A hb K hq]
  exact Singularity.source_mutuallySingular hp hq hne

theorem full_separation (hne : p ≠ q ∨ a ≠ b) (i : ℕ × ℕ) :
    (diskTilt A ha hb hp hq 1 i).MutuallySingular (diskPairLaw A hb q 1).toMeasure := by
  rcases hne with hu | hv
  · exact (disk_bulk_separation A ha hb hp hq 1 1 hu).mono_ac
      (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl
  exact tilted_separation A ha hb hp hq hv i

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
