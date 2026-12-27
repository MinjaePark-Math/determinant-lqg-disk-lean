import DiskDet.PalmOrbitDecay
import DiskDet.PalmOrbitBarrier
import DiskDet.MarkedRadialTranslation
import DiskDet.PalmLengthMixture

/-! ## PalmOrbitEnvelope -/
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
local instance bCountPalmOrbitEnvelope : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitEnvelope : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitEnvelope : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitEnvelope : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem survival_envelope (m : ℕ) {n : ℕ} (hn : 0 < n)
    (hs : slack n ≤ 4 * (n:ℝ)^(1/12:ℝ)) {a : ℝ} (ha : a ≤ 2 * ceilingAt m n) (hp : 0 ≤ a) :
    survivalRate n a ≤ envelope m n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/12)
  have ht := tolerance_nonneg n
  rw [survivalRate,smallRate,envelope_eq m hn]
  refine (add_le_add (le_refl _) (totalRate_bound hn)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold constantRate
  unfold ceilingAt tolerance at ha
  unfold tolerance
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left h (exp_pos 13).le]

theorem eventual_cube (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ u : B,
    Pstd (walkTest u m n) ≤ envelope m n ^ 3 := by
  filter_upwards [eventually_ge_atTop 100,slack_eventually] with n hn hs u
  have hp := ceiling_nonneg m n
  have h₁ := survival_envelope m (by omega) hs (by linarith : ceilingAt m n ≤ 2 * ceilingAt m n) hp
  have h₂ := survival_envelope m (by omega) hs le_rfl (by positivity : 0 ≤ 2*ceilingAt m n)
  have h₃ : smallRate n (ceilingAt m n) ≤ survivalRate n (ceilingAt m n) := by
    refine le_trans ?_ (le_add_right (le_refl _))
    unfold smallRate
    apply ENNReal.ofReal_le_ofReal
    have := tolerance_nonneg n
    gcongr
    linarith
  refine (three_factors u m hn).trans ?_
  rw [pow_succ',sq]
  exact mul_le_mul (h₃.trans h₁) (mul_le_mul h₁ h₂ (zero_le _) (zero_le _))
    (zero_le _) (zero_le _)

theorem cube_summable (m : ℕ) : (∑' n : ℕ, envelope m n ^ 3) ≠ ∞ := by
  have hs : Summable (fun n : ℕ => constantRate m ^ 3 * (n:ℝ)^(-5/4:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-5/4:ℝ) < -1)).mul_left _
  have he (n : ℕ) : envelope m n ^ 3 =
      ENNReal.ofReal (constantRate m ^ 3 * (n:ℝ)^(-5/4:ℝ)) := by
    have hp : 0 ≤ constantRate m := by unfold constantRate; positivity
    rw [envelope,← ENNReal.ofReal_pow (by positivity),mul_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp_rw [he]
  exact hs.tsum_ofReal_ne_top

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmBalanceLimit -/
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
local instance bCountPalmBalanceLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmBalanceLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmBalanceLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmBalanceLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetrizableSpace X]

omit [MetrizableSpace X] [BorelSpace X] in
theorem balance_smul {w : X →ᵇ ℝ≥0} {T S : X → X} {μ : Measure X}
    (h : balance w T S μ) (c : ℝ≥0∞) : balance w T S (c • μ) := by
  unfold balance
  rw [withDensity_smul_measure,withDensity_smul_measure,Measure.map_smul,h]

omit [MetrizableSpace X] [BorelSpace X] in
theorem finite_weight (μ : ProbabilityMeasure X) (w : X →ᵇ ℝ≥0) {T : X → X} (ht : Continuous T) :
    IsFiniteMeasure (μ.toMeasure.withDensity (weight w ∘ T)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (w.compContinuous ⟨T,ht⟩).lintegral_lt_top_of_nnreal _

theorem balance_limit {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    {w : X →ᵇ ℝ≥0} {T S : X → X} (ht : Continuous T) (hs : Continuous S)
    (h : Tendsto P atTop (𝓝 Q)) (hb : ∀ i, balance w T S (P i).toMeasure) :
    balance w T S Q.toMeasure := by
  haveI := finite_weight Q w ht
  haveI := finite_weight Q w hs
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let l := w.compContinuous ⟨T,ht⟩ * f.compContinuous ⟨T,ht⟩
  let r := w.compContinuous ⟨S,hs⟩ * f
  have hl (μ : Measure X) :
      (∫⁻ x, f x ∂(μ.withDensity (weight w ∘ T)).map T) = ∫⁻ x, l x ∂μ := by
    rw [lintegral_map f.continuous.measurable.coe_nnreal_ennreal ht.measurable,
      lintegral_withDensity_eq_lintegral_mul μ ((weight_meas w).comp ht.measurable)
        (show Measurable (fun x => (f (T x) : ℝ≥0∞)) from
          (f.continuous.measurable.coe_nnreal_ennreal).comp ht.measurable)]
    simp only [l,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul]
    rfl
  have hr (μ : Measure X) :
      (∫⁻ x, f x ∂μ.withDensity (weight w ∘ S)) = ∫⁻ x, r x ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul μ ((weight_meas w).comp hs.measurable) f.continuous.measurable.coe_nnreal_ennreal]
    simp only [r,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul]
    rfl
  rw [hl,hr]
  have hlim := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h
  apply tendsto_nhds_unique (hlim l)
  apply (hlim r).congr'
  filter_upwards with i
  rw [← hl,← hr,hb i]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarkWindow -/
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
local instance bCountPalmMarkWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmMarkWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmMarkWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmMarkWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def jointWindow : Joint →ᵇ ℝ≥0 := window.compContinuous ⟨Prod.fst,continuous_fst⟩

theorem window_nonzero {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) : finiteWindow hb hu ≠ 0 := by
  obtain ⟨A⟩ := has_smooth_basis
  intro h
  have he : (harmonicLaw b).withDensity (weight window) = 0 := by
    change (finiteWindow hb hu : Measure LocalDual) = _
    rw [h,FiniteMeasure.toMeasure_zero]
  have ht := undo (harmonicLaw b) window_pos
  rw [he,withDensity_zero_left] at ht
  have hm := harmonic_marginal A hb
  rw [← ht,Measure.map_zero] at hm
  have hc := (charge_mass hb).1
  have hh := congrArg (fun μ : Measure HarmonicSample => μ (univ ×ˢ Ioi 0)) hm
  simp only [harmonicSource,Measure.prod_prod,measure_univ,one_mul,Measure.coe_zero,Pi.zero_apply] at hh
  exact hc.ne' hh.symm

theorem mark_window {b : ℝ} (hb : 0 < b) (hu : b ≤ 3) (hm : 2 < b) :
    ∃ P : ProbabilityMeasure Joint, P.toMeasure.map Prod.fst =
      (finiteWindow hb hu).normalize.toMeasure ∧
      ∀ g, balance jointWindow (moveMark g) (inverseMark g) P.toMeasure := by
  obtain ⟨J,hj,hinv⟩ := strict_mark hm
  let μ := finiteWindow hb hu
  let ν := J.withDensity (weight jointWindow)
  have hf : ν.map Prod.fst = μ.toMeasure := by
    change (J.withDensity (weight window ∘ Prod.fst)).map Prod.fst =
      (harmonicLaw b).withDensity (weight window)
    rw [← SequenceLaw.map_density_comp J measurable_fst (weight_meas window),hj]
  let c := (μ.mass⁻¹ : ℝ≥0)
  have hc : ((c : ℝ≥0∞) • ν).map Prod.fst = μ.normalize.toMeasure := by
    rw [Measure.map_smul,hf,μ.toMeasure_normalize_eq_of_nonzero (window_nonzero hb hu)]
    rfl
  have hp : IsProbabilityMeasure ((c : ℝ≥0∞) • ν) := by
    constructor
    have he := congrArg (fun m : Measure LocalDual => m univ) hc
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using he
  refine ⟨⟨_,hp⟩,hc,fun g => balance_smul ?_ _⟩
  exact (balance_iff (move_cont g).measurable (inverse_cont g).measurable (move_left g)
    jointWindow J (fun z => window_pos z.1)).mpr (hinv g).map_eq

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCube -/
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
local instance bCountPalmCube : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCube : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCube : Nonempty B := ⟨unitMark⟩
local instance probPalmCube : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Topology
abbrev Cube := ℕ → ℝ≥0∞

variable {X Y : Type} [TopologicalSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [Nonempty X] [TopologicalSpace Y]

theorem cube_embedding (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [SecondCountableTopology X] [Nonempty X] : ∃ j : X → Cube, IsEmbedding j := by
  letI : MetricSpace X := metrizableSpaceMetric X
  let j := fun x : X => fun i => edist x (denseSeq X i)
  have hc : Continuous j := continuous_pi fun _ => continuous_id.edist continuous_const
  suffices h : IsInducing j from ⟨j,h.isEmbedding⟩
  apply isInducing_iff_nhds.mpr
  intro x
  refine le_antisymm (tendsto_iff_comap.mp (hc.tendsto _)) ?_
  intro s hs
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨i,hi⟩ := (denseRange_denseSeq X).exists_dist_lt x (half_pos hε)
  let U := {y : Cube | y i < ENNReal.ofReal (ε/2)}
  have hu : U ∈ 𝓝 (j x) := by
    change (fun y : Cube => y i) ⁻¹' Iio (ENNReal.ofReal (ε/2)) ∈ 𝓝 (j x)
    apply (continuous_apply i).continuousAt.preimage_mem_nhds
    apply gt_mem_nhds
    exact edist_lt_ofReal.mpr hi
  refine Filter.mem_comap.mpr ⟨U,hu,?_⟩
  intro z hz
  apply hs
  rw [Metric.mem_ball]
  have hd := edist_lt_ofReal.mp
    (show edist z (denseSeq X i) < ENNReal.ofReal (ε/2) from hz)
  linarith [dist_triangle_right z x (denseSeq X i)]

variable [MetrizableSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [MetrizableSpace X] [SecondCountableTopology X] [Nonempty X] in
theorem return_limit {j : X → Y} (hj : IsEmbedding j)
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto (fun n => (P n).map hj.continuous.measurable.aemeasurable)
      atTop (𝓝 (Q.map hj.continuous.measurable.aemeasurable))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf
  intro U hu
  obtain ⟨V,hv,rfl⟩ := hj.isInducing.isOpen_iff.mp hu
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hv
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply hj.continuous.measurable
    hv.measurableSet] at he
  apply ENNReal.coe_le_coe.mp
  rw [Monotone.map_liminf_of_continuousAt ENNReal.coe_mono (fun n => P n (j ⁻¹' V))
    ENNReal.continuous_coe.continuousAt
    (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩) ⟨0, by simp⟩]
  simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using he


end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCompact -/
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
local instance bCountPalmCompact : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCompact : Nonempty B := ⟨unitMark⟩
local instance probPalmCompact : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Weak subsequence compactness on compact metrizable spaces. -/
theorem compact_subseq {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (P : ℕ → ProbabilityMeasure X) :
    ∃ (u : ℕ → ℕ) (Q : ProbabilityMeasure X), StrictMono u ∧
      Tendsto (P ∘ u) atTop (𝓝 Q) := by
  letI : MetricSpace X := metrizableSpaceMetric X
  let F := fun i => BoundedContinuousFunction.mkOfCompact (tests X i)
  let K := fun i => Set.Icc (-‖F i‖) ‖F i‖
  let v := fun n i => value (P n).toFiniteMeasure (tests X i)
  have hv (n : ℕ) : v n ∈ Set.pi univ K := by
    intro i _
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    change ‖∫ x, F i x ∂(P n).toMeasure‖ ≤ _
    have ht := norm_integral_le_of_norm_le_const (μ := (P n).toMeasure) (f := ⇑(F i))
      (ae_of_all _ (fun x => (F i).norm_coe_le_norm x))
    simpa using ht
  obtain ⟨y,_,u,hu,hy⟩ := (isCompact_univ_pi (fun i => isCompact_Icc (a := -‖F i‖)
    (b := ‖F i‖))).tendsto_subseq hv
  have hm : Tendsto (fun n => (P (u n)).toMeasure.real univ) atTop (𝓝 1) := by
    simp [Measure.real]
  obtain ⟨ρ,hρ⟩ := weak_exists (μ := fun n => (P (u n)).toFiniteMeasure)
    hm (tendsto_pi_nhds.mp hy)
  have hmass : ρ.mass = 1 := by
    have ht := (FiniteMeasure.continuous_mass.tendsto _).comp hρ
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    change (1 : ℝ≥0) = ((P (u n)).toMeasure Set.univ).toNNReal
    simp
  have hr : ρ ≠ 0 := by
    intro h
    simp [h] at hmass
  refine ⟨u,ρ.normalize,hu,?_⟩
  simpa only [Function.comp_def,ProbabilityMeasure.toFiniteMeasure_normalize_eq_self] using
    FiniteMeasure.tendsto_normalize_of_tendsto hρ hr

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarkCompact -/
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
local instance bCountPalmMarkCompact : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmMarkCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmMarkCompact : Nonempty B := ⟨unitMark⟩
local instance probPalmMarkCompact : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X]

theorem mark_subsequence (P : ℕ → ProbabilityMeasure (X × B))
    {μ : ProbabilityMeasure X}
    (h : Tendsto (fun n => (P n).map measurable_fst.aemeasurable) atTop (𝓝 μ)) :
    ∃ (u : ℕ → ℕ) (Q : ProbabilityMeasure (X × B)), StrictMono u ∧
      Tendsto (P ∘ u) atTop (𝓝 Q) ∧ Q.toMeasure.map Prod.fst = μ.toMeasure := by
  obtain ⟨j,hj⟩ := cube_embedding X
  have hjm := hj.continuous.measurable
  have he := hjm.measurableEmbedding hj.injective
  obtain ⟨k,hk,hkj⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let f := Prod.map j (id : B → B)
  have hf : Topology.IsEmbedding f := hj.prodMap .id
  let g := Prod.map k (id : B → B)
  have hg : Measurable g := hk.prodMap measurable_id
  let laws := fun n => (P n).map hf.continuous.measurable.aemeasurable
  obtain ⟨u,S,hu,ht⟩ := compact_subseq laws
  have hs : S.toMeasure.map Prod.fst = μ.toMeasure.map j := by
    have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
    have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (h.comp hu.tendsto_atTop) hj.continuous
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁
      (h₂.congr' (Eventually.of_forall fun n => by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [Function.comp_apply,laws,ProbabilityMeasure.toMeasure_map]
        rw [Measure.map_map hjm measurable_fst,Measure.map_map measurable_fst hf.continuous.measurable]
        rfl)))
  let Q := S.map hg.aemeasurable
  have hQ : Q.map hf.continuous.measurable.aemeasurable = S := by
    have ha : ∀ᵐ z ∂S.toMeasure, z.1 ∈ Set.range j := by
      apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
      rw [hs]
      exact ae_map_mem_range j he.measurableSet_range μ.toMeasure
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hf.continuous.measurable hg]
    refine (Measure.map_congr (show f ∘ g =ᵐ[S.toMeasure] id from ?_)).trans Measure.map_id
    filter_upwards [ha] with z hz
    obtain ⟨x,hx⟩ := hz
    exact Prod.ext (show j (k z.1) = z.1 by rw [← hx,show k (j x) = x from congrFun hkj x]) rfl
  refine ⟨u,Q,hu,return_limit hf ?_,?_⟩
  · rw [hQ]
    exact ht
  · change (S.toMeasure.map g).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg,show Prod.fst ∘ g = k ∘ Prod.fst from rfl,
      ← Measure.map_map hk measurable_fst,hs,Measure.map_map hk hjm,hkj,Measure.map_id]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCriticalMark -/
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
local instance bCountPalmCriticalMark : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCriticalMark : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCriticalMark : Nonempty B := ⟨unitMark⟩
local instance probPalmCriticalMark : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Remove the finite weighting after the invariant balance identity passes
to the weak limit. -/
theorem unweight_mark {J : Measure Joint} {b : ℝ}
    (hj : J.map Prod.fst = truncated b)
    (hi : ∀ g, balance jointWindow (moveMark g) (inverseMark g) J) :
    Marked (harmonicLaw b) (change target) (inverseEdge target) := by
  let v := weight jointWindow
  have hv : Measurable v := weight_meas _
  have hm : Measurable v⁻¹ := hv.inv
  let δ := J.withDensity v⁻¹
  have hd : δ.withDensity v = J := by
    rw [show δ = J.withDensity v⁻¹ from rfl,← withDensity_mul J hm hv,
      show v⁻¹ * v = 1 by
        funext x
        exact ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (window_pos x.1).ne')
          ENNReal.coe_ne_top,withDensity_one]
  refine ⟨δ,?_,fun g => ⟨(move_cont g).measurable,?_⟩⟩
  · have hf : Measurable (weight window)⁻¹ := (weight_meas window).inv
    change (J.withDensity ((weight window)⁻¹ ∘ Prod.fst)).map Prod.fst = _
    rw [← SequenceLaw.map_density_comp J measurable_fst hf,hj,truncated,undo _ window_pos]
  · apply (balance_iff (move_cont g).measurable (inverse_cont g).measurable (move_left g)
      jointWindow δ (fun z => window_pos z.1)).mp
    rw [hd]
    exact hi g

theorem critical_harmonic_mark :
    Marked (harmonicLaw 2) (change target) (inverseEdge target) := by
  let b := fun n : ℕ => 2 + 1/((n:ℝ)+1)
  have hb (n) : 2 < b n := lt_add_of_pos_right _ (by positivity)
  have hp (n) : 0 < b n := two_pos.trans (hb n)
  have hu (n) : b n ≤ 3 := by
    unfold b
    linarith [one_div_le_one_div_of_le (one_pos (α := ℝ)) (show 1 ≤ (n:ℝ)+1 by simp)]
  have ht : Tendsto b atTop (𝓝 2) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP hi using fun n => mark_window (hp n) (hu n) (hb n)
  let ν := finiteWindow two_pos (by norm_num)
  have hn : ν ≠ 0 := window_nonzero _ _
  have he : Tendsto (fun n => (P n).map measurable_fst.aemeasurable) atTop (𝓝 ν.normalize) :=
    (FiniteMeasure.tendsto_normalize_of_tendsto (window_tendsto hp hu ht) hn).congr'
      (Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective (hP n).symm)
  letI : PolishSpace LocalDual := isClosed_coherent.polishSpace
  obtain ⟨u,Q,_,hQ,hf⟩ := mark_subsequence P he
  apply unweight_mark (J := (ν.mass : ℝ≥0∞) • Q.toMeasure)
  · rw [Measure.map_smul,hf]
    exact congrArg (fun m : FiniteMeasure LocalDual => m.toMeasure) ν.self_eq_mass_smul_normalize.symm
  · intro g
    exact balance_smul (balance_limit (move_cont g) (inverse_cont g) hQ
      (fun i => hi (u i) g)) _

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmRestoreMark -/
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
local instance bCountPalmRestoreMark : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmRestoreMark : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmRestoreMark : Nonempty B := ⟨unitMark⟩
local instance probPalmRestoreMark : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem full_mark (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (h : Marked (harmonicLaw b) (change target) (inverseEdge target)) :
    Marked (localLaw A p b) (change target) (inverseEdge target) := by
  obtain ⟨J,hj,hg⟩ := h
  haveI : SigmaFinite J := SigmaFinite.of_map _ measurable_fst.aemeasurable
    (by rw [hj]; exact harm_sigma A hb)
  let G := (gaussianLaw A.e).toMeasure
  let f := fun z : Joint × H0 => (restoreH p (z.1.1,z.2),z.1.2)
  have hf : Measurable f := ((restoreH_meas p).comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  refine ⟨(J.prod G).map f,?_,fun g => ⟨(move_cont g).measurable,?_⟩⟩
  · have he : (harmonicLaw b).prod G =
        (J.prod G).map (Prod.map Prod.fst id) := by
      simpa only [hj,Measure.map_id] using Measure.map_prod_map J G measurable_fst measurable_id
    rw [split_local A hp hb,he,Measure.map_map measurable_fst hf,
      Measure.map_map (restoreH_meas p) (measurable_fst.prodMap measurable_id)]
    rfl
  · have hi := gff_preserving g target A A
    have he := Measure.map_prod_map J G (hg g).measurable hi.measurable
    rw [(hg g).map_eq,hi.map_eq] at he
    refine Eq.trans ?_ (congrArg (Measure.map f) he.symm)
    rw [Measure.map_map (hg g).measurable hf,
      Measure.map_map hf ((hg g).measurable.prodMap hi.measurable)]
    apply Measure.map_congr
    filter_upwards with z
    refine Prod.ext ?_ rfl
    change pull g target (z.1.1 + (1/p) • localCode z.2) + localCode (logField target g) =
      pull g target z.1.1 + localCode (logField target g) +
        (1/p) • localCode ((onDensity g target).adjoint z.2)
    rw [map_add,map_smul,pull_code,add_right_comm]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarkCriterion -/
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
local instance bCountPalmMarkCriterion : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmMarkCriterion : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmMarkCriterion : Nonempty B := ⟨unitMark⟩
local instance probPalmMarkCriterion : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Theorem 1.5 (i) iff (iii), including the critical endpoint.
In particular the forward implication uses no assumption of critical chaos. -/
theorem mark_criterion (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    2 ≤ b ↔ Marked (localLaw A p b) (change target) (inverseEdge target) := by
  refine ⟨fun h => full_mark A hp hb ?_, boundary_threshold target A hp hb⟩
  rcases h.eq_or_lt with h | h
  · rw [← h]
    exact critical_harmonic_mark
  · exact strict_mark h

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCritical -/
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
local instance bCountPalmOrbitCritical : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCritical : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCritical : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCritical : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Summability uniformly in the boundary ray, for each fixed barrier height. -/
theorem walk_summable (m : ℕ) :
    ∃ a : ℕ → ℝ≥0∞, (∑' n, a n) ≠ ∞ ∧ ∀ n u, Pstd (walkTest u m n) ≤ a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_cube m)
  let f := fun n : ℕ => if n < N then (1 : ℝ) else 0
  have hs : Summable f := (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
    (f := f) (fun i hi => if_neg (mt Finset.mem_range.mpr hi))).summable
  refine ⟨fun n => ENNReal.ofReal (f n) + envelope m n ^ 3,?_,?_⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hs.tsum_ofReal_ne_top,cube_summable m⟩
  intro n u
  dsimp only
  by_cases hn : n < N
  · rw [show f n = 1 from if_pos hn,ENNReal.ofReal_one]
    exact le_add_right (prob_le_one)
  exact le_add_left (hN n (not_lt.mp hn) u)

/-- Critical endpoint of the embedding criterion by the orbit integral,
without a hypothesis on critical chaos or a candidate disk law. -/
theorem critical_embedding (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) :=
  critical_of_walk A hp walk_summable

theorem critical_haar {M : Measure Triple} (hm : DiskHaar target M)
    (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    Embedded (localLaw A p 2) M (change target) (chartOf target) := by
  obtain ⟨c,hc,hf,rfl⟩ := haar_multiple target hm
  obtain ⟨δ,hδ,hu⟩ := critical_embedding A hp
  haveI : SigmaFinite δ := hδ
  refine ⟨c⁻¹ • δ,?_,(uniform_scale target _ _ c hf).mpr ?_⟩
  · have he : (c⁻¹).toNNReal • δ = c⁻¹ • δ := by
      ext s
      rw [Measure.smul_apply,Measure.smul_apply,Measure.nnreal_smul_coe_apply,ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc),smul_eq_mul]
    rw [← he]
    infer_instance
  · rw [smul_smul,ENNReal.mul_inv_cancel hc hf,one_smul]
    exact hu

/-- Theorem 1.5, equivalence of clauses (i), (ii) and (iii). The subsequent
identification of the disk law by perimeter is a separate assertion. -/
theorem embedding_criterion {M : Measure Triple} (hm : DiskHaar target M)
    (A : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    let L := localLaw A p b
    (2 ≤ b ↔ Embedded L M (change target) (chartOf target)) ∧
    (Embedded L M (change target) (chartOf target) ↔
      Marked L (change target) (inverseEdge target)) := by
  obtain ⟨h₁,h₂⟩ := necessary_implications target hm A hp hb
  have h₃ (h : 2 ≤ b) : Embedded (localLaw A p b) M (change target) (chartOf target) := by
    rcases h.eq_or_lt with he|hlt
    · rw [← he]
      exact critical_haar hm A hp
    · exact strict_embedding hm A hp hlt
  exact ⟨⟨h₃,h₂ ∘ h₁⟩,⟨h₁,h₃ ∘ h₂⟩⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearBarrier -/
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
local instance bCountPalmNearBarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearBarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearBarrier : Nonempty B := ⟨unitMark⟩
local instance probPalmNearBarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Survival estimate without a terminal condition, used for boundary mass. -/
def lowRead (n m : ℕ) := {y : Ω | ∀ j ≤ n, y j ≤ slack n + m + 8}

theorem low_meas (n m : ℕ) : MeasurableSet (lowRead n m) := by
  simp only [lowRead,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

def readAt (u : B) (x : Ω) (j : ℕ) := obs (nearProbe u j) x

theorem readAt_meas (u : B) : Measurable (readAt u) :=
  measurable_pi_lambda _ fun _ => obs_meas _

def lowRate (m n : ℕ) := survivalRate n (ceilingAt (m+4) n) + (totalRate n + totalRate n)

theorem low_estimate (u : B) (m : ℕ) {n : ℕ} (hn : 100 ≤ n) :
    Pstd (readAt u ⁻¹' lowRead n m) ≤ lowRate m n := by
  have hi : readAt u ⁻¹' lowRead n m ⊆
      stays (cutSet n) (terminal u n) (n/3) (ceilingAt (m+4) n) ∪
        (errorSet (angleError u) n ∪ errorSet (radialError u n) n) := by
    intro x hx
    by_cases he : x ∈ errorSet (angleError u) n ∪ errorSet (radialError u n) n
    · exact Or.inr he
    rw [mem_union,not_or] at he
    refine Or.inl (fun j hj => ?_)
    have h : j ≤ n := by omega
    have ha := (abs_le.mp (outside_error he.1 h)).1
    have hb := (abs_le.mp (outside_error he.2 h)).1
    have hc : obs (nearProbe u j) x ≤ slack n + m + 8 := hx j h
    unfold angleError at ha
    unfold radialError at hb
    change walk u n j x ≤ _
    unfold ceilingAt
    push_cast
    linarith
  exact (measure_mono hi).trans ((measure_union_le _ _).trans
    (add_le_add (forwards_rate u hn (ceiling_nonneg _ _))
      ((measure_union_le _ _).trans (add_le_add (angle_error _ _) (radial_error _ _)))))

def driftRead (δ : ℝ) (n m : ℕ) :=
  {y : Ω | ∀ j ≤ n, y j ≤ slack n + m + 4 + δ*j}

theorem drift_meas (δ : ℝ) (n m : ℕ) : MeasurableSet (driftRead δ n m) := by
  simp only [driftRead,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

theorem drift_le_density (u : B) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 2) (n m : ℕ) :
    Pstd (readAt u ⁻¹' driftRead δ n m) ≤
      ∫⁻ x in readAt u ⁻¹' lowRead n m, bias (-δ) (pt n u) x ∂Pstd := by
  have ht := tilt_test (nearProbe u) (nearProbe_lt u) (pt_lt n u) (-δ)
    (measurable_one.indicator (low_meas n m))
  have hm := (readAt_meas u) (low_meas n m)
  rw [← lintegral_indicator hm]
  refine le_trans ?_ (le_of_eq (Eq.trans ht.symm ?_))
  · rw [← lintegral_indicator_one ((readAt_meas u) (drift_meas δ n m))]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ readAt u ⁻¹' driftRead δ n m
    · have he : (fun i => obs (nearProbe u i) x + -δ/2*K (nearProbe u i) (pt n u)) ∈
          lowRead n m := by
        intro j hj
        have hk : 2*(j:ℝ)-4 ≤ K (nearProbe u j) (pt n u) :=
          nearProbe_K u (r_nonneg n) (r_lt n) (r_mono hj)
        have h : obs (nearProbe u j) x ≤ slack n + m + 4 + δ*j := hx j hj
        linarith [mul_le_mul_of_nonneg_left hk hd]
      dsimp only
      rw [indicator_of_mem hx,indicator_of_mem he]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact zero_le _
  · apply lintegral_congr
    intro x
    change _ * (lowRead n m).indicator 1 (readAt u x) = _
    by_cases h : readAt u x ∈ lowRead n m
    · rw [indicator_of_mem h,indicator_of_mem (mem_preimage.mpr h),Pi.one_apply,mul_one]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt mem_preimage.mp h),mul_zero]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearDensity -/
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
local instance bCountPalmNearDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearDensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearDensity : Nonempty B := ⟨unitMark⟩
local instance probPalmNearDensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem point_tilt_unit {w : ℂ} (hw : ‖w‖ < 1) (a : ℝ) :
    (∫⁻ x, bias a w x ∂Pstd) = 1 := by
  simpa using tilt_test (fun _ : Unit => w) (fun _ => hw) hw a
    (F := fun _ => 1) measurable_const

theorem density_cut {s a t : ℝ} (hs : 0 ≤ s) (ht : (s+1)*a^2*t ≤ 4) (y : ℝ) :
    HalfPlane.tilt (a/2) (2*t) y ≤ ENNReal.ofReal (exp 2) +
      ENNReal.ofReal (exp (-s)) * HalfPlane.tilt (((s+1)*a)/2) (2*t) y := by
  unfold HalfPlane.tilt
  by_cases h : a/2*y - (a/2)^2*(2*t)/2 ≤ 2
  · exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h))
  refine le_add_left ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_left (not_le.mp h).le hs]

theorem density_control {n : ℕ} {a : ℝ} (ht : (slack n+1)*a^2*n ≤ 4)
    (u : B) (E : Set Ω) :
    (∫⁻ x in E, bias a (pt n u) x ∂Pstd) ≤
      ENNReal.ofReal (exp 2) * Pstd E + ENNReal.ofReal (exp (-slack n)) := by
  let b := (slack n+1)*a
  have h : ∀ x, bias a (pt n u) x ≤ ENNReal.ofReal (exp 2) +
      ENNReal.ofReal (exp (-slack n)) * bias b (pt n u) x := by
    intro x
    rw [bias,bias,pt_diag]
    exact density_cut (slack_nonneg _) ht _
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left measurable_const,setLIntegral_const,
    lintegral_const_mul _ (bias_meas _ _)]
  apply add_le_add le_rfl
  have hu := setLIntegral_le_lintegral (μ := Pstd) E (bias b (pt n u))
  rw [point_tilt_unit (pt_lt _ _)] at hu
  exact mul_le_of_le_one_right (zero_le _) hu

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearRoot -/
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
local instance bCountPalmNearRoot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearRoot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearRoot : Nonempty B := ⟨unitMark⟩
local instance probPalmNearRoot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def smallMassRate (m n : ℕ) :=
  ENNReal.ofReal (Real.exp 2) * lowRate m n + ENNReal.ofReal (Real.exp (-slack n))

theorem drift_estimate (u : B) {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 2)
    {n : ℕ} (hn : 100 ≤ n) (ht : (slack n+1)*δ^2*n ≤ 4) (m : ℕ) :
    Pstd (readAt u ⁻¹' driftRead δ n m) ≤ smallMassRate m n := by
  have h : (slack n+1)*(-δ)^2*n ≤ 4 := by rwa [neg_sq]
  exact (drift_le_density u hd hu n m).trans ((density_control h u _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (low_estimate u m hn) (zero_le _)) _))

def passNet (δ : ℝ) (n m : ℕ) :=
  {p : B × Ω | (fun j => readNet p j) ∈ driftRead δ n m}

theorem passNet_meas (δ : ℝ) (n m : ℕ) : MeasurableSet (passNet δ n m) :=
  (measurable_pi_lambda _ readNet_meas) (drift_meas δ n m)

theorem passNet_seen (u : B) (x : Ω) (δ : ℝ) (n m : ℕ) :
    netProbes.seen (x,u) ∈ passNet δ n m ↔ readAt u x ∈ driftRead δ n m := by
  simp only [passNet,mem_setOf_eq,readNet,Probes.seen,netProbes,Nat.unpair_pair]
  rfl

theorem passNet_estimate {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 2)
    {n : ℕ} (hn : 100 ≤ n) (ht : (slack n+1)*δ^2*n ≤ 4) (m : ℕ) :
    (∫⁻ z, ∫⁻ x, (passNet δ n m).indicator 1 (netProbes.seen (x,z))
      ∂Pstd ∂mCircle) ≤ smallMassRate m n := by
  calc
    _ ≤ ∫⁻ _ : B, smallMassRate m n ∂mCircle := by
      apply lintegral_mono
      intro u
      refine le_trans ?_ (drift_estimate u hd hu hn ht m)
      rw [← lintegral_indicator_one ((readAt_meas u) (drift_meas δ n m))]
      apply lintegral_mono
      intro x
      dsimp only
      by_cases h : readAt u x ∈ driftRead δ n m
      · rw [indicator_of_mem ((passNet_seen _ _ _ _ _).mpr h),
          indicator_of_mem (mem_preimage.mpr h)]
        exact le_rfl
      · rw [indicator_of_notMem (mt (passNet_seen _ _ _ _ _).mp h)]
        exact zero_le _
    _ = _ := by simp

theorem passNet_clear {a : ℝ} (ha : 0 < a) (hb : a ≤ 2) {n m : ℕ}
    {r : ℝ} (hr : radiusAt n ≤ r) (hr' : r ≤ 1) {x : Ω} (hx : x ∈ goodGrid m) (z : B) :
    netProbes.cleared a r (x,z) ∈ passNet (2-a) n m := by
  intro j hj
  have hk : 2*(j:ℝ) - 4 ≤ K (nearProbe z j) (ray r z) := by
    rcases hr'.eq_or_lt with h|h
    · rw [h]
      exact grid_lower _ _
    exact nearProbe_K z ((r_nonneg _).trans hr) h ((r_mono hj).trans hr)
  have he : obs (nearProbe z j) x ≤ 2*(j:ℝ)+slack j+m :=
    hx j ⟨gridIndex j z,grid_lt j z⟩
  simp only [readNet,Probes.cleared,netProbes,Nat.unpair_pair]
  change obs (nearProbe z j) x - a/2*K (nearProbe z j) (ray r z) ≤ _
  linarith [slack_mono hj,mul_le_mul_of_nonneg_left hk ha.le]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end
