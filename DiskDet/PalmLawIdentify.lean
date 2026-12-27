import DiskDet.PalmLawCut
import DiskDet.PalmRestoredLaw

/-! ## PalmLawResidual -/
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
local instance bCountPalmLawResidual : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawResidual : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawResidual : Nonempty B := ⟨unitMark⟩
local instance probPalmLawResidual : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

abbrev Input := ℝ × Chart

def removeAverage (w : LocalDual) := w - localRead average w • localCode oneImage
def remainderAt (M : ℕ) (z : Input) :=
  z.1 • removeAverage z.2.1 -
    localCode (Sobolev.observe (∑ j ∈ Finset.range (2*M), (localModes z).1 j • planeMode j))

def exceptionAt (M : ℕ) (ε : ℝ) : Set Input :=
  {z | ∃ t : Test, ‖(readTest t).comp Sobolev.observe‖^2 * ε <
    |localRead t (remainderAt M z)|^2}

theorem exception_open (M : ℕ) (ε : ℝ) : IsOpen (exceptionAt M ε) := by
  rw [exceptionAt,setOf_exists]
  apply isOpen_iUnion
  intro t
  apply isOpen_lt continuous_const
  unfold remainderAt removeAverage localModes
  fun_prop

variable (A : SmoothBasis)
include A

theorem average_sum {v : Ω}
    (hs : Summable (fun j => v j • planeMode j)) :
    readTest average (harmonicSum v) = 0 := by
  have h := (hs.hasSum.mapL Sobolev.observe).mapL (readTest average)
  have he (j : ℕ) : readTest average (Sobolev.observe (planeMode j)) = 0 :=
    (Sobolev.probes A.e A.ortho).constant_w j
  simp only [map_smul,he,smul_zero] at h
  exact h.unique (hasSum_zero)

theorem remove_sum {v : Ω} (hs : Summable (fun j => v j • planeMode j))
    (c : ℝ) :
    removeAverage (localCode (harmonicSum v + c • oneImage)) = localCode (harmonicSum v) := by
  have ho : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  simp [removeAverage,localRead_code,average_sum A hs,ho]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawSample -/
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
local instance bCountPalmLawSample : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawSample : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawSample : Nonempty B := ⟨unitMark⟩
local instance probPalmLawSample : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def soundAt (z : Input) :=
  z.1 • removeAverage z.2.1 = localCode (harmonicSum (localModes z).1)

theorem sound_center (a : ℝ) (k : ℝ≥0) (r : ℝ) (x : Chart) :
    soundAt (r,centerShift a k x) ↔ soundAt (r,x) := by
  obtain ⟨A⟩ := has_smooth_basis
  have he : (localModes (r,centerShift a k x)).1 = (localModes (r,x)).1 := by
    funext i
    have ho : readTest (Sobolev.moment i) oneImage = 0 :=
      (Sobolev.probes A.e A.ortho).harmonic_c i
    simp only [localModes,centerShift,map_sub,map_smul,localRead_code,ho,smul_zero,sub_zero]
  have hc : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  unfold soundAt
  rw [he]
  simp only [removeAverage,centerShift,map_sub,map_smul,localRead_code,hc,smul_eq_mul,
    mul_one]
  rw [sub_smul (localRead average x.1) (2/a * Real.log k) (localCode oneImage),
    sub_sub_sub_cancel_right]

theorem sample_sound {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂sub_tilt ha hb, soundAt (1/boundaryCharge a,unitChart ha hb x) := by
  obtain ⟨A⟩ := has_smooth_basis
  filter_upwards [background_modes ha hb,affine_agreement ha hb,chart_sample_modes ha hb,
    sample_length (charge_pos ha) ha hb] with x hx hs hm hl
  have he := hx 1
  simp only [background,NNReal.coe_one,Real.log_one,mul_zero,zero_smul,add_zero] at he
  unfold soundAt
  rw [hm,hl.1]
  change (1/boundaryCharge a) • removeAverage (unitChart ha hb x).1 =
    localCode (harmonicSum (affineModes a x))
  rw [← unit_code,← remove_sum A hs.1 (additive ha hb x 1),← he,map_smul]
  simp only [removeAverage,map_smul,smul_sub,smul_eq_mul,smul_smul]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawException -/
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
local instance bCountPalmLawException : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawException : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawException : Nonempty B := ⟨unitMark⟩
local instance probPalmLawException : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def inputLaw (a : ℝ) (ν : ProbabilityMeasure Chart) : ProbabilityMeasure Input :=
  (diracProba (1 / boundaryCharge a)).prod ν

theorem input_eval (a : ℝ) (ν : ProbabilityMeasure Chart) :
    (inputLaw a ν).toMeasure = ν.toMeasure.map (fun z => (1/boundaryCharge a,z)) := by
  simp only [inputLaw,ProbabilityMeasure.toMeasure_prod,diracProba,
    ProbabilityMeasure.coe_mk,Measure.dirac_prod]

theorem sound_exception (M : ℕ) (ε : ℝ) {z : Input}
    (hz : soundAt z) (he : z ∈ exceptionAt M ε) :
    ε ≤ planeTail M (localModes z) := by
  obtain ⟨t,ht⟩ := he
  unfold remainderAt at ht
  unfold soundAt at hz
  rw [hz,← map_sub,harmonicSum,← map_sub,localRead_code] at ht
  let T := (readTest t).comp Sobolev.observe
  have hb (v : Plain) : |readTest t (Sobolev.observe v)|^2 ≤ ‖T‖^2 * ‖v‖^2 := by
    rw [← mul_pow,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
  exact le_of_not_gt fun h => ht.not_ge ((hb _).trans
    (mul_le_mul_of_nonneg_left h.le (sq_nonneg _)))

theorem sub_input {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (inputLaw a (nearChart ha hb)).toMeasure =
      (sub_tilt ha hb).map (fun x =>
        (1/boundaryCharge a,centerShift a (criticalScale a) (unitChart ha hb x))) := by
  rw [input_eval,nearChart,centered,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_prodMk_left (centerShift_cont _ _).measurable]
  exact Measure.map_map (measurable_prodMk_left.comp (centerShift_cont _ _).measurable)
    (unitChart_meas ha hb)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawEstimate -/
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
local instance bCountPalmLawEstimate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawEstimate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawEstimate : Nonempty B := ⟨unitMark⟩
local instance probPalmLawEstimate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem sub_exception (M : ℕ) (ε : ℝ) {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ENNReal.ofReal ε * (inputLaw a (nearChart ha hb)).toMeasure (exceptionAt M ε) ≤
      ENNReal.ofReal (expense a / (M+1)) := by
  obtain ⟨A⟩ := has_smooth_basis
  let h : a ∈ Ioc (0:ℝ) 2 := ⟨ha,hb.le⟩
  let μ := (inputLaw a (nearChart ha hb)).toMeasure
  have he : μ.map localModes = (familyModes A h).toMeasure := by
    change (modesLaw a (nearChart ha hb)).toMeasure = _
    rw [nearChart,ignore_center,familyModes,unitFamily,dif_pos hb]
  let f := fun w : TranslationTail.Record => ENNReal.ofReal (planeTail M w)
  have hf : AEMeasurable f (μ.map localModes) := by
    rw [he]
    exact (family_tail A h M).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hm := continuous_localModes.measurable
  have hh := family_tail_mean A h M
  change (∫⁻ w, f w ∂(familyModes A h).toMeasure) ≤ _ at hh
  rw [← he,lintegral_map' hf hm.aemeasurable] at hh
  refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ (hf.comp_measurable hm) (ENNReal.ofReal ε)).trans hh)
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  have hj : Measurable (fun x =>
      (1/boundaryCharge a,centerShift a (criticalScale a) (unitChart ha hb x))) :=
    measurable_const.prodMk ((centerShift_cont _ _).measurable.comp (unitChart_meas ha hb))
  unfold μ
  rw [sub_input]
  refine (Measure.map_apply hj (exception_open M ε).measurableSet).le.trans ?_
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hj.aemeasurable _)
  filter_upwards [sample_sound ha hb] with x hx hx'
  exact ENNReal.ofReal_le_ofReal (sound_exception M ε ((sound_center _ _ _ _).mpr hx) hx')

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawPassage -/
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
local instance bCountPalmLawPassage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawPassage : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawPassage : Nonempty B := ⟨unitMark⟩
local instance probPalmLawPassage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
variable (A : SmoothBasis)

theorem input_limit :
    Tendsto (fun i => inputLaw (approach i) (nearChart (approach_pos i) (approach_lt i)))
      atTop (𝓝 (inputLaw 2 (criticalChart A))) := by
  have hq : Tendsto (fun i => boundaryCharge (approach i)) atTop (𝓝 (boundaryCharge 2)) :=
    (tendsto_const_nhds.div approach_limit (by norm_num)).add (approach_limit.div_const 2)
  have hr : Tendsto (fun i => 1 / boundaryCharge (approach i)) atTop (𝓝 (1 / boundaryCharge 2)) :=
    tendsto_const_nhds.div hq (by norm_num [boundaryCharge])
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hr).prodMk_nhds
      (criticalChart_limit A approach_pos approach_lt approach_limit))

theorem critical_exception (M : ℕ) (ε : ℝ) :
    ENNReal.ofReal ε * (inputLaw 2 (criticalChart A)).toMeasure (exceptionAt M ε) ≤
      ENNReal.ofReal (expense 2 / (M+1)) := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (input_limit A) (exception_open M ε)
  have he : ContinuousAt expense 2 := by
    unfold expense momentCost ModeChange.speed boundaryCharge
    fun_prop (disch := norm_num)
  have ht := (he.tendsto.comp approach_limit).div_const ((M:ℝ)+1)
  refine (mul_le_mul_of_nonneg_left h (zero_le _)).trans ?_
  rw [← (tendsto_const_nhds (f := atTop (α := ℕ)) (x := ENNReal.ofReal ε)).liminf_eq,
    ← (ENNReal.tendsto_ofReal ht).liminf_eq]
  exact ENNReal.le_liminf_mul.trans (liminf_le_liminf
    (Eventually.of_forall fun i => sub_exception M ε (approach_pos i) (approach_lt i)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawFrequent -/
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
local instance bCountPalmLawFrequent : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawFrequent : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawFrequent : Nonempty B := ⟨unitMark⟩
local instance probPalmLawFrequent : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem critical_frequent (A : SmoothBasis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂(inputLaw 2 (criticalChart A)).toMeasure, ∃ᶠ M in atTop, z ∉ exceptionAt M ε := by
  let μ := (inputLaw 2 (criticalChart A)).toMeasure
  have hn (n : ℕ) : μ (⋂ M ≥ n, exceptionAt M ε) = 0 := by
    have ht : Tendsto (fun M : ℕ => expense 2 / (M+1)) atTop (𝓝 0) := by
      simpa only [mul_one_div,mul_zero] using
        (show Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (expense 2)
    have h : ENNReal.ofReal ε * μ (⋂ M ≥ n, exceptionAt M ε) ≤ ENNReal.ofReal 0 := by
      apply ge_of_tendsto (ENNReal.tendsto_ofReal ht)
      filter_upwards [eventually_ge_atTop n] with M hM
      exact (mul_le_mul_of_nonneg_left (measure_mono
        (iInter₂_subset M hM)) (zero_le _)).trans (critical_exception A M ε)
    rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero,mul_eq_zero] at h
    exact h.resolve_left (ENNReal.ofReal_pos.mpr hε).ne'
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null hn)
  intro z hz
  have he : ∀ᶠ M in atTop, z ∈ exceptionAt M ε := by
    change ¬ ∃ᶠ M in atTop, z ∉ exceptionAt M ε at hz
    simpa only [not_frequently,not_not] using hz
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr hn⟩

theorem residual_limit {z : Input}
    (hs : Summable (fun j => (localModes z).1 j • planeMode j)) :
    Tendsto (fun M => remainderAt M z) atTop
      (𝓝 (z.1 • removeAverage z.2.1 - localCode (harmonicSum (localModes z).1))) := by
  have ht : Tendsto (fun M : ℕ => 2*M) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun _ h => by omega
  exact tendsto_const_nhds.sub (localCode.continuous.continuousAt.tendsto.comp
    (Sobolev.observe.continuous.continuousAt.tendsto.comp
      (hs.hasSum.tendsto_sum_nat.comp ht)))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawSound -/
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
local instance bCountPalmLawSound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawSound : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawSound : Nonempty B := ⟨unitMark⟩
local instance probPalmLawSound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem sound_of_frequent {z : Input}
    (hs : Summable (fun j => (localModes z).1 j • planeMode j))
    (hf : ∀ n : ℕ, ∃ᶠ M in atTop, z ∉ exceptionAt M (1 / (n+1))) : soundAt z := by
  unfold soundAt
  apply sub_eq_zero.mp
  apply dual_ext
  intro t
  rw [map_zero]
  let L := localRead t (z.1 • removeAverage z.2.1 - localCode (harmonicSum (localModes z).1))
  let c := ‖(readTest t).comp Sobolev.observe‖^2
  have ht : Tendsto (fun M => |localRead t (remainderAt M z)|^2) atTop (𝓝 (|L|^2)) :=
    (((localRead t).continuous.continuousAt.tendsto.comp (residual_limit hs)).abs).pow 2
  have hb (n : ℕ) : |L|^2 ≤ c * (1 / (n+1)) := by
    by_contra! h
    obtain ⟨M,hM,hu⟩ := ((hf n).and_eventually (ht.eventually (lt_mem_nhds h))).exists
    exact hM ⟨t,hu⟩
  have hl := (show Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
  have he := ge_of_tendsto hl (Eventually.of_forall hb)
  rw [mul_zero,sq_abs] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem critical_sound (A : SmoothBasis) :
    ∀ᵐ x ∂(criticalChart A).toMeasure, soundAt (1/boundaryCharge 2,x) := by
  have h : (inputLaw 2 (criticalChart A)).toMeasure.map localModes =
      (familyModes A (show (2:ℝ) ∈ Ioc (0:ℝ) 2 from ⟨two_pos,le_rfl⟩)).toMeasure := by
    rw [familyModes,unitFamily,dif_neg (lt_irrefl _)]
    rfl
  have hs : ∀ᵐ z ∂(inputLaw 2 (criticalChart A)).toMeasure,
      Summable (fun j => (localModes z).1 j • planeMode j) := by
    apply ae_of_ae_map (p := fun w : TranslationTail.Record =>
      Summable (fun j => w.1 j • planeMode j)) continuous_localModes.measurable.aemeasurable
    rw [h]
    exact (family_tail A ⟨two_pos,le_rfl⟩ 0).1.mono fun _ hw => hw.summable
  have he : ∀ᵐ z ∂(inputLaw 2 (criticalChart A)).toMeasure, soundAt z := by
    filter_upwards [hs,ae_all_iff.mpr (fun n : ℕ =>
      critical_frequent A (show 0 < (1:ℝ)/(n+1) by positivity))] with z hz hf
    exact sound_of_frequent hz hf
  rw [input_eval] at he
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable he

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawGlobal -/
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
local instance bCountPalmLawGlobal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawGlobal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawGlobal : Nonempty B := ⟨unitMark⟩
local instance probPalmLawGlobal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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


open SequenceLaw

def recoverChart (x : Chart) : DiskPair :=
  ((measurable_localCode.measurableEmbedding localCode_injective).invFun x.1, asPerimeter x.2)

theorem recoverChart_meas : Measurable recoverChart :=
  ((measurable_localCode.measurableEmbedding localCode_injective).measurable_invFun.comp
    measurable_fst).prodMk ((show Continuous asPerimeter from
      ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp measurable_snd)

theorem recover_sub {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :
    recoverChart (unitChart ha hb x) = rawUnit ha hb x := by
  refine Prod.ext ?_ rfl
  unfold recoverChart
  rw [← unit_code]
  exact (measurable_localCode.measurableEmbedding localCode_injective).leftInverse_invFun _

theorem recover_sound {a : ℝ} (ha : 0 < a) {x : Chart}
    (hx : soundAt (1/boundaryCharge a,x)) :
    localCode (recoverChart x).1 = x.1 := by
  let v := (localModes (1/boundaryCharge a,x)).1
  let w := boundaryCharge a • harmonicSum v + localRead average x.1 • oneImage
  have he : localCode w = x.1 := by
    unfold w v
    rw [map_add,map_smul,map_smul,← show
      (1/boundaryCharge a) • removeAverage x.1 =
        localCode (harmonicSum (localModes (1/boundaryCharge a,x)).1) from hx,
      smul_smul,one_div,mul_inv_cancel₀ (charge_positive ha).ne',one_smul,removeAverage,
      sub_add_cancel]
  change localCode ((measurable_localCode.measurableEmbedding localCode_injective).invFun x.1) = _
  rw [← he,(measurable_localCode.measurableEmbedding localCode_injective).leftInverse_invFun w]

variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

def globalFamily : Sobolev.Ensemble :=
  (unitFamily A ha).map recoverChart_meas.aemeasurable

theorem global_sub (hb : a < 2) :
    globalFamily A ha = unitEnsemble ha.1 hb := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [globalFamily,ProbabilityMeasure.toMeasure_map,unitFamily,dif_pos hb]
  change ((sub_tilt ha.1 hb).map (unitChart ha.1 hb)).map recoverChart = _
  rw [Measure.map_map recoverChart_meas (unitChart_meas ha.1 hb),
    show recoverChart ∘ unitChart ha.1 hb = rawUnit ha.1 hb from funext (recover_sub _ _)]
  rfl

theorem recover_chart :
    ∀ᵐ x ∂(unitFamily A ha).toMeasure, localCode (recoverChart x).1 = x.1 := by
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    rw [unitFamily,dif_neg (lt_irrefl _)]
    exact (critical_sound A).mono fun _ h => recover_sound two_pos h
  rw [unitFamily,dif_pos hl]
  apply (ae_map_iff (unitChart_meas ha.1 hl).aemeasurable
    (measurableSet_eq_fun (measurable_localCode.comp recoverChart_meas.fst) measurable_fst)).mpr
  exact ae_of_all _ fun x => by simp only [Function.comp_apply,recover_sub,unit_code]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawLocal -/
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
local instance bCountPalmLawLocal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawLocal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawLocal : Nonempty B := ⟨unitMark⟩
local instance probPalmLawLocal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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


open SequenceLaw
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem global_harmonic :
    ∀ᵐ x ∂(globalFamily A ha).toMeasure, WeakHarmonic x.1 := by
  rw [globalFamily,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (p := fun z : DiskPair => WeakHarmonic z.1)
    recoverChart_meas.aemeasurable (isClosed_weakHarmonic.preimage continuous_fst).measurableSet).mpr
  filter_upwards [recover_chart A ha,family_harmonic A ha] with z hz hh
  rw [← localHarmonic_code,hz]
  exact hh

theorem scaled_family {L : ℝ} (hl : 0 < L) :
    (scaled (globalFamily A ha) a L.toNNReal).toMeasure.map localPair =
    (atLength a L (unitFamily A ha)).toMeasure := by
  rw [scaled,ProbabilityMeasure.toMeasure_map,atLength_eval,
    Measure.map_map localPair_meas (background_continuous _ _).measurable,
    globalFamily,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (localPair_meas.comp (background_continuous _ _).measurable) recoverChart_meas]
  apply Measure.map_congr
  filter_upwards [recover_chart A ha] with x hx
  apply Prod.ext
  · simp only [Function.comp_apply,localPair,background,map_smul,map_add,
      Real.coe_toNNReal _ hl.le,hx,putLength,coefficients]
  · rfl

theorem family_local (p : ℝ) {L : ℝ} (hl : 0 < L) :
    (qDisk A (globalFamily A ha) p a L.toNNReal).toMeasure.map localPair =
    fullAt A p a L (unitFamily A ha) := by
  let σ := (scaled (globalFamily A ha) a L.toNNReal).toMeasure
  let G := (gaussianLaw A.e).toMeasure
  have he : (σ.map localPair).prod G = (σ.prod G).map (Prod.map localPair id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map σ G localPair_meas measurable_id
  rw [qDisk,jointLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map localPair_meas (continuous_addGaussian _).measurable,
    fullAt,← scaled_family A ha hl,he,Measure.map_map (addBulk_meas p)
      (localPair_meas.prodMap measurable_id)]
  congr 1
  funext z
  simp only [Function.comp_apply,localPair,addGaussian,addBulk,map_add,map_smul]
  rfl

theorem family_fixed_bulk (L : ℝ≥0) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let P := fun n => pairLaw A (scaled (globalFamily A ha) a L) n p q
    (∀ n, (P n).toMeasure = (qDisk A (globalFamily A ha) p a L).toMeasure.withDensity
      (perimeterWeight A energyDet n p q)) ∧
    (∀ n, (P n).toMeasure.map Prod.snd =
      (globalFamily A ha).toMeasure.map (dilate L ∘ Prod.snd)) ∧
    Tendsto P atTop (𝓝 (qDisk A (globalFamily A ha) q a L)) :=
  fixed_perimeter A energyDet_formula (global_harmonic A ha) a L hp hq


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawSeries -/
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
local instance bCountPalmLawSeries : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawSeries : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawSeries : Nonempty B := ⟨unitMark⟩
local instance probPalmLawSeries : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def recordAt (a : ℝ) (x : Chart) : TranslationTail.Record := localModes (1/boundaryCharge a,x)

theorem recordAt_meas (a : ℝ) : Measurable (recordAt a) :=
  continuous_localModes.measurable.comp measurable_prodMk_left

variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem record_law :
    (unitFamily A ha).toMeasure.map (recordAt a) = (familyModes A ha).toMeasure := by
  change _ = (inputLaw a (unitFamily A ha)).toMeasure.map localModes
  rw [input_eval,Measure.map_map continuous_localModes.measurable measurable_prodMk_left]
  rfl

theorem family_series :
    ∀ᵐ x ∂(unitFamily A ha).toMeasure,
      HasSum (fun j => (recordAt a x).1 j • planeMode j)
        (Readout.field id planeMode (recordAt a x).1) := by
  apply ae_of_ae_map (p := fun w : TranslationTail.Record =>
      HasSum (fun j => w.1 j • planeMode j) (Readout.field id planeMode w.1))
    (recordAt_meas a).aemeasurable
  rw [record_law]
  exact (family_data A ha (show (0:ℝ) < 1 by norm_num)).converges

theorem expand_sound {a : ℝ} (h : 0 < a) {x : Chart}
    (hx : soundAt (1/boundaryCharge a,x)) (L : ℝ≥0) :
    (background a L (recoverChart x)).1 = harmonicSum (recordAt a x).1 +
      ((1 / boundaryCharge a) * (localRead average x.1 + 2 / a * Real.log L)) • oneImage := by
  apply localCode_injective
  change (1/boundaryCharge a) • removeAverage x.1 =
    localCode (harmonicSum (recordAt a x).1) at hx
  simp only [background,map_smul,map_add,recover_sound h (x := x) hx,← hx,removeAverage,
    smul_sub,smul_add,smul_smul,mul_add,add_smul]
  abel

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawExpand -/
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
local instance bCountPalmLawExpand : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawExpand : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawExpand : Nonempty B := ⟨unitMark⟩
local instance probPalmLawExpand : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def sumRead (v : Ω) := Sobolev.observe (Readout.field id planeMode v)

theorem sumRead_meas : Measurable sumRead := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology Plain := Lp.SecondCountableTopology
  letI : MeasurableSpace Plain := borel _
  letI : BorelSpace Plain := ⟨rfl⟩
  exact Sobolev.observe.continuous.measurable.comp (Readout.measurable_field id planeMode)

variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem family_sound :
    ∀ᵐ x ∂(unitFamily A ha).toMeasure, soundAt (1/boundaryCharge a,x) := by
  rcases ha.2.eq_or_lt with he|hl
  · subst a
    rw [unitFamily,dif_neg (lt_irrefl _)]
    exact critical_sound A
  have hh := family_series A ha
  rw [unitFamily,dif_pos hl] at hh ⊢
  let F := fun x : Chart => (1/boundaryCharge a) • removeAverage x.1
  let G := fun x : Chart => localCode (sumRead (recordAt a x).1)
  have hm : MeasurableSet {x | F x = G x} := by
    apply measurableSet_eq_fun _ (measurable_localCode.comp
      (sumRead_meas.comp (recordAt_meas a).fst))
    unfold F removeAverage
    fun_prop
  have he : ∀ᵐ x ∂(radialChart ha.1 hl).toMeasure, F x = G x := by
    apply (ae_map_iff (unitChart_meas ha.1 hl).aemeasurable hm).mpr
    filter_upwards [sample_sound ha.1 hl,ae_of_ae_map (unitChart_meas ha.1 hl).aemeasurable
      hh] with x hx hs
    change F (unitChart ha.1 hl x) = localCode (sumRead (recordAt a (unitChart ha.1 hl x)).1)
    rw [sumRead,← hs.tsum_eq]
    exact hx
  filter_upwards [he,hh] with z hz hs
  change F z = localCode (harmonicSum (recordAt a z).1)
  rw [harmonicSum,hs.tsum_eq]
  exact hz

theorem family_erase {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂(unitFamily A ha).toMeasure.prod (SequenceLaw.source p), ∀ L,
      eraseMode A ((background a L (recoverChart z.1)).1 + Readout.field id (bulk A.e) z.2) =
        centeredSample A (z.2,recordAt a z.1) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (family_sound A ha),
    Measure.quasiMeasurePreserving_fst.ae (family_series A ha),
    Measure.quasiMeasurePreserving_snd.ae (bulk_ae A hp)] with z hx hs hy L
  have he := coordinates_series A z.2 (recordAt a z.1).1
    ((1 / boundaryCharge a) * (localRead average z.1.1 + 2 / a * Real.log L)) hy hs.summable
  rw [expand_sound ha.1 hx L,add_comm,← add_assoc,eraseMode,harmonicSum,he,hs.tsum_eq]
  simp [centeredSample]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLawIdentify -/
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
local instance bCountPalmLawIdentify : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLawIdentify : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLawIdentify : Nonempty B := ⟨unitMark⟩
local instance probPalmLawIdentify : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)

theorem family_identification {p : ℝ} (hp : 0 < p) (L : ℝ≥0) :
    (qDisk A (globalFamily A ha) p a L).toMeasure.map (eraseMode A ∘ Prod.fst) =
      (familyCenter A ha hp).toMeasure := by
  let μ := (unitFamily A ha).toMeasure
  let ν := SequenceLaw.source p
  let f := background a L ∘ recoverChart
  let g := recordAt a
  have hf := (background_continuous a L).measurable.comp (recoverChart_meas)
  have hg := recordAt_meas a
  have he : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf measurable_id
  have hd : ν.prod (μ.map g) = (ν.prod μ).map (Prod.map id g) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν μ measurable_id hg
  have ho := FixedBoundary.measurable_observe («B» := Perimeter) (bulk A.e)
  have hr := (erase_meas A).comp (show Measurable (Prod.fst : DiskPair → H0) from measurable_fst)
  rw [qDisk,jointLaw_eq A _ hp,scaled,ProbabilityMeasure.toMeasure_map,
    globalFamily,ProbabilityMeasure.toMeasure_map]
  change _ = ((SequenceLaw.source p).prod (familyModes A ha).toMeasure).map (centeredSample A)
  rw [← record_law]
  change ((((μ.map (recoverChart)).map (background a L)).prod ν).map
    (FixedBoundary.observe (bulk A.e))).map _ =
      (ν.prod (μ.map g)).map (centeredSample A)
  rw [Measure.map_map (background_continuous a L).measurable (recoverChart_meas),
    he,hd,Measure.map_map hr ho,Measure.map_map (hr.comp ho) (hf.prodMap measurable_id),
    Measure.map_map (measurable_centeredSample A) (measurable_id.prodMap hg),
    ← Measure.prod_swap (μ := μ) (ν := ν),
    Measure.map_map ((measurable_centeredSample A).comp (measurable_id.prodMap hg)) measurable_swap]
  apply Measure.map_congr
  filter_upwards [family_erase A ha hp] with z hz
  exact hz L


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
