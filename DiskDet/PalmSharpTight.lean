import DiskDet.PalmNearShift
import DiskDet.PalmRestoredLaw
import DiskDet.MarkedRadialTranslation

/-! ## PalmNearScalar -/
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
local instance bCountPalmNearScalar : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearScalar : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearScalar : Nonempty B := ⟨unitMark⟩
local instance probPalmNearScalar : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

def totals (i : ℕ) (x : Ω) := weightIntegral (scaledChaos (ha i) (hb i) x)

theorem total_meas (i : ℕ) : Measurable (totals ha hb i) :=
  (size_meas (scaled_meas (ha i) (hb i))).ennreal_toReal

theorem shifted_convergence {Y : Ω → ℝ}
    (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) (k : ℕ × ℕ) :
    TendstoInMeasure Pstd (fun n => totals ha hb n ∘ pushed k) atTop (Y ∘ pushed k) := by
  apply (CriticalLength.inProbability_iff Pstd (fun i =>
    ((total_meas ha hb i).comp (pushed_meas k)).aestronglyMeasurable)).mp
  intro u hu
  obtain ⟨v,hv,hx⟩ := hy u hu
  exact ⟨v,hv,ae_of_ae_map (pushed_meas k).aemeasurable ((pushed_ac k).ae_le hx)⟩

def laplaceRecord (Y : Ω → ℝ) (x : Ω) (k : ℕ × ℕ) := Y (pushed k x)
def rebuilt (Y : Ω → ℝ) (x : Ω) := fromTests (laplaceRecord Y x)

theorem scalar_subsequence (h : Tendsto a atTop (𝓝 2)) {Y : Ω → ℝ}
    (hy : CriticalLength.InProbability Pstd (totals ha hb) Y)
    (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ x ∂Pstd,
      Tendsto (fun i => scaledChaos (ha (u (v i))) (hb (u (v i))) x) atTop (𝓝 (rebuilt Y x)) ∧
      ∀ k, value (rebuilt Y x) (tiltFunction k 2) = laplaceRecord Y x k := by
  have hs (j : ℕ) := (shifted_convergence ha hb hy j.unpair).comp hu.tendsto_atTop
  obtain ⟨v,hv,hv'⟩ := simultaneous (F := fun j i x => totals ha hb (u i) (pushed j.unpair x))
    (Y := fun j x => Y (pushed j.unpair x)) hs
  refine ⟨v,hv,?_⟩
  have he : ∀ᵐ x ∂Pstd, ∀ k, ∀ i, totals ha hb i (pushed k x) =
      value (scaledChaos (ha i) (hb i) x) (tiltFunction k (a i)) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => shifted_mass _ _ _
  filter_upwards [he,hv'] with x hx ht
  apply fromTests_limit (μ := fun i => scaledChaos (ha (u (v i))) (hb (u (v i))) x)
    (h.comp (hu.comp hv).tendsto_atTop)
  intro k
  have hk := ht (Nat.pair k.1 k.2)
  simp only [Nat.unpair_pair,Prod.mk.eta] at hk
  exact hk.congr' (Eventually.of_forall fun i => hx _ _)

theorem scalar_to_measure (h : Tendsto a atTop (𝓝 2)) {Y : Ω → ℝ}
    (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) :
    ∃ V : Ω → FiniteMeasure B, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) V ∧
      ∀ᵐ x ∂Pstd, ∀ k, value (V x) (tiltFunction k 2) = laplaceRecord Y x k := by
  obtain ⟨w,_,hw⟩ := scalar_subsequence ha hb h hy id strictMono_id
  obtain ⟨V,hm,he⟩ := measurable_version
    (ν := fun n => scaledChaos (ha (w n)) (hb (w n)))
    (ρ := rebuilt Y) (fun _ => scaled_meas _ _) (hw.mono fun _ hx => hx.1)
  refine ⟨V,hm,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := scalar_subsequence ha hb h hy u hu
    refine ⟨v,hv,?_⟩
    filter_upwards [he,hv'] with x hx ht
    rw [hx]
    exact ht.1
  · filter_upwards [he,hw] with x hx ht
    rw [hx]
    exact ht.2

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCriticalModes -/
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
local instance bCountPalmCriticalModes : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCriticalModes : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCriticalModes : Nonempty B := ⟨unitMark⟩
local instance probPalmCriticalModes : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change


variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem ignore_center (k : ℝ≥0) (ν : ProbabilityMeasure Chart) :
    modesLaw a (centered a k ν) = modesLaw a ν := by
  obtain ⟨A⟩ := has_smooth_basis
  apply ProbabilityMeasure.toMeasure_injective
  simp only [modesLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    diracProba,ProbabilityMeasure.coe_mk]
  rw [Measure.dirac_prod,Measure.dirac_prod,Measure.map_map continuous_localModes.measurable
    measurable_prodMk_left,Measure.map_map continuous_localModes.measurable
    measurable_prodMk_left,centered,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_localModes.measurable.comp measurable_prodMk_left)
      (centerShift_cont _ _).measurable]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  funext i
  have ho : readTest (Sobolev.moment i) oneImage = 0 :=
    (Sobolev.probes A.e A.ortho).harmonic_c i
  simp only [Function.comp_apply,localModes,centerShift,map_sub,map_smul,
    localRead_code,ho,smul_zero,sub_zero]

def nearChart := centered a (criticalScale a) (radialChart ha hb)

theorem near_modes : (modesLaw a (nearChart ha hb)).toMeasure = biasedModes ha hb := by
  rw [nearChart,ignore_center,modes_eq]

theorem near_formula : TranslationTail.Formula (modesLaw a (nearChart ha hb)).toMeasure
    (MobiusChart.second target) (boundaryCharge a) (speed (boundaryCharge a) a) (4/a^2-2) := by
  rw [near_modes]
  exact (sampled_translation ha hb target_primitive).2

theorem near_harmonic : ∀ᵐ z ∂(nearChart ha hb).toMeasure, LocalHarmonic z.1 :=
  centered_harmonic _ _ (chart_harmonic ha hb)

theorem critical_modes_of_limit {β : ℕ → ℝ}
    (hpos : ∀ i, 0 < β i) (hsub : ∀ i, β i < 2) (hβ : Tendsto β atTop (𝓝 2))
    {ν : ProbabilityMeasure Chart}
    (h : Tendsto (fun i => nearChart (hpos i) (hsub i)) atTop (𝓝 ν)) :
    TranslationTail.Formula (modesLaw 2 ν).toMeasure (MobiusChart.second target) 2 2 (-1) :=
  TranslationTail.critical_formula _ hβ (modesLaw_limit hβ h)
    (fun i => near_formula (hpos i) (hsub i))

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCriticalPassage -/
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
local instance bCountPalmCriticalPassage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCriticalPassage : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCriticalPassage : Nonempty B := ⟨unitMark⟩
local instance probPalmCriticalPassage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change


/-! Reduction at the endpoint. Both convergence premises are explicit.
No subcritical disk identity or critical translation law is assumed. -/
variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hs : ∀ i, β i < 2)
  (hβ : Tendsto β atTop (𝓝 2)) (A : SmoothBasis)

theorem harmonic_limit_unique {ν σ : ProbabilityMeasure Chart}
    (hn : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hs : ∀ᵐ z ∂σ.toMeasure, LocalHarmonic z.1)
    (h : combined A localCode ν = combined A localCode σ) : ν = σ := by
  have he := (recover_joint A localCoefficient_code
    (hn.mono fun z hz => (localHarmonic_iff _).mp hz)).2
  rw [h,(recover_joint A localCoefficient_code
    (hs.mono fun z hz => (localHarmonic_iff _).mp hz)).2] at he
  have hu := congrArg (Measure.map Prod.snd) he
  simp only [Measure.map_snd_prod,measure_univ,one_smul] at hu
  exact ProbabilityMeasure.toMeasure_injective hu.symm

include hβ in
theorem endpoint_of_limits {V : Ω → Perimeter} (hv : Measurable V)
    (hg : ∀ᵐ y ∂Pstd, finite (V y) ≠ 0 ∧ NoAtoms (finite (V y)).toMeasure)
    (hl : CriticalLength.InProbability Pstd (fun i => nearLength (hp i) (hs i)) V)
    {μ : ProbabilityMeasure Chart}
    (hd : Tendsto (fun i => combined A localCode (nearChart (hp i) (hs i))) atTop (𝓝 μ)) :
    ∃ (ν : ProbabilityMeasure Chart) (c : ℝ), 0 < c ∧
      μ = combined A localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => nearChart (hp i) (hs i)) atTop (𝓝 ν) ∧
      Tendsto (fun i => diskConstant (hp i) (hs i) * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 c) ∧
      DiskConclusions target 2 c ν (decoder A 2 2 V) ∧
      TranslationTail.Formula (modesLaw 2 ν).toMeasure (MobiusChart.second target) 2 2 (-1) := by
  have hh (i : ℕ) := chart_harmonic (hp i) (hs i)
  have hr (i : ℕ) := chart_diffuse (hp i) (hs i)
  have he (i : ℕ) := radial_one_charge (hp i) (hs i) A (charge_pos (hp i))
  have ht := ordinary_limit A target hp hs hβ (fun i => radialJ_meas (hp i) (hs i))
    (decoder_meas A 2 2 hv) (fun i => radialJ_shift (hp i) (hs i))
    (decoder_shift A two_pos 2 V) (nearLength_limit A hp hs hl) (critical_good A hg)
    hr hh (μ := μ)
  simp_rw [chart_resampling] at ht
  obtain ⟨ν,c,hc,heq,hν,hc',_,hfull⟩ :=
    ht hd _ (fun i => diskConstant_pos (hp i) (hs i)) he
  obtain ⟨σ,hσ,_,hcomb,hlim,_⟩ :=
    local_split A (fun i => near_harmonic (hp i) (hs i)) hd
  have hu := harmonic_limit_unique A hσ hν (hcomb.symm.trans heq)
  subst σ
  exact ⟨ν,c,hc,heq,hν,hlim,hc',hfull,critical_modes_of_limit hp hs hβ hlim⟩

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearPerimeter -/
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
local instance bCountPalmNearPerimeter : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearPerimeter : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearPerimeter : Nonempty B := ⟨unitMark⟩
local instance probPalmNearPerimeter : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak
open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

def convertLength (μ : FiniteMeasure B) : Perimeter := pack μ.toMeasure

theorem convert_meas : Measurable convertLength := pack_meas.comp measurable_subtype_coe

theorem convert_map (μ : FiniteMeasure B) :
    finite (convertLength μ) = μ.map rim.symm := by
  apply Subtype.ext
  change (finite (convertLength μ)).toMeasure = (μ.map rim.symm).toMeasure
  rw [← back,convertLength,pack_length]
  rfl

theorem convert_cont : Continuous convertLength := by
  change Continuous (fun μ => finite (convertLength μ))
  simp_rw [convert_map]
  exact FiniteMeasure.continuous_map rim.symm.continuous

theorem convert_diffuse (μ : FiniteMeasure B) [NoAtoms μ.toMeasure] :
    NoAtoms (finite (convertLength μ)).toMeasure := by
  rw [← back,convertLength,pack_length]
  constructor
  intro x
  rw [Measure.map_apply rim.symm.continuous.measurable (measurableSet_singleton x),
    show rim.symm ⁻¹' {x} = {rim x} by ext y; exact rim.symm.apply_eq_iff_eq_symm_apply]
  exact measure_singleton _

theorem convert_mass (μ : FiniteMeasure B) :
    ((finite (convertLength μ)).mass:ℝ) = weightIntegral μ := by
  change ((finite (convertLength μ)).toMeasure univ).toReal = _
  rw [← length_mass,convertLength,pack_length]
  rfl

theorem convert_scaled {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :
    convertLength (scaledChaos ha hb x) = nearLength ha hb x := by
  apply length_injective
  rw [convertLength,pack_length,nearLength,length_dilate,pack_length]
  rfl

theorem record_total {μ : FiniteMeasure B} {Y : Ω → ℝ} {x : Ω}
    (hr : ∀ k, value μ (tiltFunction k 2) = laplaceRecord Y x k) :
    weightIntegral μ = Y x := by
  have h : pushed (0,0) x = x := by
    funext j
    simp [pushed,Subcritical.shift,direction]
  have he := hr (0,0)
  rw [laplaceRecord,h] at he
  simpa [value,tiltFunction,exponent,weightIntegral] using he

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearDiagonal -/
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
local instance bCountPalmNearDiagonal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearDiagonal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearDiagonal : Nonempty B := ⟨unitMark⟩
local instance probPalmNearDiagonal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak
open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

theorem error_diagonal {F : ℕ → ℕ → Ω → ℝ} {G : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure Pstd (F i) atTop (G i)) :
    ∃ v : ℕ → ℕ, TendstoInMeasure Pstd
      (fun i x => F i (v i) x - G i x) atTop (fun _ => 0) := by
  let ε := fun i : ℕ => (1:ℝ) / (i+1)
  have hp (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (i : ℕ) : ∃ j, Pstd {x | ε i ≤ ‖F i j x - G i x‖} ≤ ENNReal.ofReal (ε i) :=
    ((tendstoInMeasure_iff_norm.mp (h i) _ (hp i)).eventually
      (ge_mem_nhds (ENNReal.ofReal_pos.mpr (hp i)))).exists
  choose v hv using he
  refine ⟨v,tendstoInMeasure_iff_norm.mpr fun δ hd => ?_⟩
  have ht := ENNReal.tendsto_ofReal hl
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hl.eventually (ge_mem_nhds hd)] with i hi
  refine le_trans (measure_mono ?_) (hv i)
  intro x hx
  simp only [mem_setOf, sub_zero] at hx ⊢
  exact le_trans hi hx

def scaledRaw (a r : ℝ) (x : Ω) :=
  (criticalScale a:ℝ) * RadialPairMoment.mass mCircle a r x

theorem scaled_raw_limit {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Irad) (hl : Tendsto r atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun i => scaledRaw a (r i)) atTop
      (fun x => weightIntegral (scaledChaos ha hb x)) := by
  apply (CriticalLength.inProbability_iff Pstd (fun i =>
    (measurable_const.mul
      (measurable_approx a (r i)).stronglyMeasurable.integral_prod_left'.measurable
      ).aestronglyMeasurable)).mp
  intro u hu
  obtain ⟨v,hv,he⟩ := sub_converges ha hb r hr hl u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [he,regular_ae] with x hx hx'
  have ht := (NNReal.continuous_coe.tendsto _).comp (FiniteMeasure.continuous_mass.tendsto _ |>.comp hx)
  have hpair (i : ℕ) : ((cutoff a (r i) (hr i) x).mass:ℝ) =
      RadialPairMoment.mass mCircle a (r i) x := by
    have hh := pair_cutoff (a := a) 1 (fun _ => zero_le_one) (hr i) hx'
    simpa [← weight_as_test,weightIntegral,value,RadialMeasure.base] using hh
  rw [weight_as_test,scaledChaos,← FiniteMeasure.testAgainstNN_one,FiniteMeasure.smul_testAgainstNN_apply,FiniteMeasure.testAgainstNN_one,smul_eq_mul,NNReal.coe_mul]
  refine (ht.const_mul (criticalScale a:ℝ)).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg ((criticalScale a:ℝ) * ·) (hpair (u (v i)))

theorem raw_realization {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {Y : Ω → ℝ} (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) :
    ∃ (b r : ℕ → ℝ), (∀ i, 0 < b i) ∧ (∀ i, b i < 2) ∧ (∀ i, r i ∈ Irad) ∧
      ∀ᵐ x ∂Pstd, Tendsto (fun i => scaledRaw (b i) (r i) x) atTop (𝓝 (Y x)) := by
  obtain ⟨r,hr,hl⟩ := radii_exist
  obtain ⟨v,hv⟩ := error_diagonal (F := fun i j => scaledRaw (a i) (r j))
    (G := totals ha hb) (fun i => scaled_raw_limit (ha i) (hb i) hr hl)
  obtain ⟨u,hu,h⟩ := hv.exists_seq_tendsto_ae
  obtain ⟨w,hw',hw⟩ := hy u hu
  refine ⟨fun i => a (u (w i)),fun i => r (v (u (w i))),fun _ => ha _,fun _ => hb _,
    fun _ => hr _,?_⟩
  filter_upwards [h,hw] with x hx hx'
  have hh := (hx.comp hw'.tendsto_atTop).add hx'
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearDelete -/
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
local instance bCountPalmNearDelete : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearDelete : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearDelete : Nonempty B := ⟨unitMark⟩
local instance probPalmNearDelete : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem uniform_delete (n : ℕ) (x : Ω)
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 2 → ∀ r ∈ Irad, ∀ z : B,
      approx a r z (Readout.splice 1 0 n x) ≤ C * approx a r z x ∧
      approx a r z x ≤ C * approx a r z (Readout.splice 1 0 n x) := by
  let f := fun w : ℂ => Readout.partialSum (fun j => mode j w) n x
  have hc : Continuous f := by
    apply continuous_finset_sum
    intro j _
    exact continuous_const.smul (continuous_mode j)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.exp K, (Real.exp_pos _).le, ?_⟩
  intro a ha hb r hr z
  let w := (r : ℂ) * z.val
  have hw : ‖w‖ < 1 := (radial_norm hr.1 z).trans_lt hr.2
  have ht : Tendsto (fun k => Readout.partialSum (fun j => mode j w) (id k) x)
      atTop (𝓝 (field x w)) :=
    ((field_locally hx).hasSum (mem_ball_zero_iff.mpr hw)).tendsto_sum_nat
  have he := Readout.field_splice id strictMono_id _ x ht 1 0 n
  have he' : Readout.field id (fun j => mode j w) x = field x w := ht.limUnder_eq
  have hb' : |a / 2 * f w| ≤ K := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < a / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : a / 2 ≤ 1)).trans
      (hK w (mem_closedBall_zero_iff.mpr hw.le))
  rw [abs_le] at hb'
  dsimp only [f,w] at hb' he he'
  unfold approx UniformEmbedding.weight
  rw [he, he', smul_eq_mul, smul_eq_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

theorem estimate_pair {f g : B → ℝ} {C : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hm : Measurable g)
    (h : ∀ z, f z ≤ C * g z) (h' : ∀ z, g z ≤ C * f z) :
    (∫ z, f z ∂mCircle) ≤ C * (∫ z, g z ∂mCircle) := by
  by_cases hi : Integrable g mCircle
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hf) (hi.const_mul C) (ae_of_all _ h)
  · have hn : ¬ Integrable f mCircle := by
      intro hfi
      apply hi
      apply (hfi.const_mul C).mono' hm.aestronglyMeasurable
      filter_upwards with z
      rw [Real.norm_of_nonneg (hg z)]
      exact h' z
    rw [integral_undef hn, integral_undef hi, mul_zero]

theorem raw_comparison {a r : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ 2)
    (hr : ∀ i, r i ∈ Irad) (n : ℕ) :
    ∀ᵐ x ∂Pstd, ∃ C : ℝ, ∀ i,
      scaledRaw (a i) (r i) (Readout.splice 1 0 n x) ≤ C * scaledRaw (a i) (r i) x ∧
      scaledRaw (a i) (r i) x ≤ C * scaledRaw (a i) (r i) (Readout.splice 1 0 n x) := by
  filter_upwards [weighted_ae] with x hx
  obtain ⟨C,_,hc⟩ := uniform_delete n x hx
  have hm (b s : ℝ) (y : Ω) : Measurable (fun z => approx b s z y) := by
    have h := (measurable_approx b s).comp
      (show Measurable (fun z : B => (z,y)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  have hp (b s : ℝ) (y : Ω) (z : B) : 0 ≤ approx b s z y := (Real.exp_pos _).le
  refine ⟨C,fun i => ?_⟩
  have he := hc _ (ha i) (hb i) _ (hr i)
  unfold scaledRaw
  constructor
  · rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    exact estimate_pair (hp _ _ _) (hp _ _ _) (hm _ _ _) (fun z => (he z).1) (fun z => (he z).2)
  · rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    exact estimate_pair (hp _ _ _) (hp _ _ _) (hm _ _ _) (fun z => (he z).2) (fun z => (he z).1)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearPositive -/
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
local instance bCountPalmNearPositive : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearPositive : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearPositive : Nonempty B := ⟨unitMark⟩
local instance probPalmNearPositive : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem scaledRaw_nonneg (a r : ℝ) (x : Ω) : 0 ≤ scaledRaw a r x :=
  mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem scalar_zero_one {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {Y : Ω → ℝ} (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) :
    Pstd {x | Y x = 0} = 0 ∨ Pstd {x | Y x = 0} = 1 := by
  obtain ⟨b,r,hp,hs,hr,hl⟩ := raw_realization ha hb hy
  have hind : iIndep coordSigma Pstd :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hm (i : ℕ) : Measurable (scaledRaw (b i) (r i)) :=
    measurable_const.mul (measurable_approx _ _).stronglyMeasurable.integral_prod_left'.measurable
  apply ChartLimit.zero_one_of_tail_versions Pstd coordSigma
    (fun j => (measurable_pi_apply j).comap_le) hind
  intro n
  let T := {x | Tendsto (fun k => scaledRaw (b k) (r k) x) atTop (𝓝 0)}
  have ht : MeasurableSet T := measurableSet_tendsto (𝓝 0) hm
  refine ⟨Readout.splice 1 0 n ⁻¹' T, ht.preimage (delete_measurable n), ?_⟩
  filter_upwards [hl,raw_comparison hp (fun i => (hs i).le) hr n] with x hx hc
  obtain ⟨C,hc⟩ := hc
  apply propext
  change Y x = 0 ↔ Tendsto (fun k => scaledRaw (b k) (r k) (Readout.splice 1 0 n x))
    atTop (𝓝 0)
  constructor
  · intro he
    rw [he] at hx
    exact squeeze_zero (fun _ => scaledRaw_nonneg _ _ _) (fun k => (hc k).1)
      (by simpa only [mul_zero] using hx.const_mul C)
  · intro he
    exact tendsto_nhds_unique hx (squeeze_zero (fun _ => scaledRaw_nonneg _ _ _)
      (fun k => (hc k).2) (by simpa only [mul_zero] using he.const_mul C))

theorem scalar_positive {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {Y : Ω → ℝ} (hy : CriticalLength.InProbability Pstd (totals ha hb) Y)
    (hn : Pstd {x | Y x = 0} ≠ 1) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  have he := (scalar_zero_one ha hb hy).resolve_right hn
  have hh : ∀ᵐ x ∂Pstd, Y x ≠ 0 := by
    rw [ae_iff]
    simpa using he
  obtain ⟨_,_,_,_,_,hl⟩ := raw_realization ha hb hy
  filter_upwards [hh,hl] with x hx ht
  exact lt_of_le_of_ne (ge_of_tendsto' ht fun _ => scaledRaw_nonneg _ _ _) (Ne.symm hx)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearPair -/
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
local instance bCountPalmNearPair : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearPair : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearPair : Nonempty B := ⟨unitMark⟩
local instance probPalmNearPair : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak
open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

def pairDraw : Kernel Perimeter (B × B) := PerimeterDraw.draw.prod PerimeterDraw.draw

def closePairs (δ : ℝ) : Set (B × B) := {z | dist z.1 z.2 < δ}

theorem close_open (δ : ℝ) : IsOpen (closePairs δ) :=
  isOpen_lt (continuous_fst.dist continuous_snd) continuous_const

def same : Set (B × B) := {z | z.1 = z.2}

theorem same_meas : MeasurableSet same :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

theorem pair_liminf {ν : Perimeter} {V : ℕ → Perimeter}
    (h : Tendsto V atTop (𝓝 ν)) (hp : finite ν ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    pairDraw ν same ≤ liminf (fun i => pairDraw (V i) (closePairs δ)) atTop := by
  have ht := (pointLaw_continuousAt hp).tendsto.comp h
  have ht' : Tendsto (fun i => (pointLaw (V i)).prod (pointLaw (V i))) atTop
      (𝓝 ((pointLaw ν).prod (pointLaw ν))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (ht.prodMk_nhds ht)
  have he (μ : Perimeter) : pairDraw μ =
      ((pointLaw μ).prod (pointLaw μ)).toMeasure := by
    rw [pairDraw,Kernel.prod_apply,← pointLaw_eq]
    rfl
  refine (measure_mono (μ := pairDraw ν) (t := closePairs δ) ?_).trans ?_
  · intro z hz
    change z.1 = z.2 at hz
    exact (dist_eq_zero.mpr hz).trans_lt hd
  · simp_rw [he]
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht' (close_open δ)

theorem diffuse_of_pair {ν : Perimeter} (hp : finite ν ≠ 0)
    (he : pairDraw ν same = 0) : NoAtoms (finite ν).toMeasure := by
  have hn : NoAtoms (PerimeterDraw.draw ν) := by
    apply (ChartLimit.noAtoms_iff_two_marks _).mpr
    rw [ae_iff]
    rw [pairDraw,Kernel.prod_apply] at he
    simpa only [not_not,same] using he
  constructor
  intro x
  have hx := measure_singleton (μ := PerimeterDraw.draw ν) (rim x)
  rw [draw_positive hp,Measure.smul_apply,smul_eq_mul] at hx
  have hu := (mul_eq_zero.mp hx).resolve_left
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  rw [← back,Measure.map_apply rim.symm.continuous.measurable (measurableSet_singleton x),
    show rim.symm ⁻¹' {x} = {rim x} by ext y; exact rim.symm.apply_eq_iff_eq_symm_apply]
  exact hu

def separated (U : ℕ → Ω → Perimeter) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
    (∫⁻ x, pairDraw (U i x) (closePairs δ) ∂Pstd) ≤ ε

theorem diffuse_of_separated {U : ℕ → Ω → Perimeter} {V : Ω → Perimeter}
    (hu : ∀ i, Measurable (U i)) (hv : Measurable V)
    (hl : CriticalLength.InProbability Pstd U V)
    (hp : ∀ᵐ x ∂Pstd, finite (V x) ≠ 0) (hs : separated U) :
    ∀ᵐ x ∂Pstd, NoAtoms (finite (V x)).toMeasure := by
  have hm : Measurable fun x => pairDraw (V x) same :=
    (Measure.measurable_coe same_meas).comp (pairDraw.measurable.comp hv)
  have he : (∫⁻ x, pairDraw (V x) same ∂Pstd) = 0 := by
    by_contra hn
    obtain ⟨ε,hε,hb⟩ := exists_between (pos_of_ne_zero hn)
    obtain ⟨δ,hd,hd'⟩ := hs ε hε
    obtain ⟨v,hv',ht⟩ := hl id strictMono_id
    let f := fun i x => pairDraw (U (v i) x) (closePairs δ)
    have hf (i : ℕ) : Measurable (f i) :=
      (Measure.measurable_coe (close_open δ).measurableSet).comp
        (pairDraw.measurable.comp (hu _))
    apply hb.not_ge
    refine le_trans (b := ∫⁻ x, liminf (fun i => f i x) atTop ∂Pstd) ?_
      ((lintegral_liminf_le hf).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ht,hp] with x hx hx'
      exact pair_liminf (V := fun i => U (v i) x) hx hx' hd
    · refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨i,h₁,h₂⟩ := (h.and (hv'.tendsto_atTop.eventually hd')).exists
      exact h₁.trans h₂
  filter_upwards [hp,(lintegral_eq_zero_iff hm).mp he] with x hx hz
  exact diffuse_of_pair hx hz

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearEndpoint -/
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
local instance bCountPalmNearEndpoint : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearEndpoint : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearEndpoint : Nonempty B := ⟨unitMark⟩
local instance probPalmNearEndpoint : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak
open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hs : ∀ i, β i < 2)
  (hβ : Tendsto β atTop (𝓝 2))

theorem length_measurable (i : ℕ) : Measurable (nearLength (hp i) (hs i)) := by
  simpa only [Function.comp_def,convert_scaled] using
    (convert_meas.comp (scaled_meas (hp i) (hs i)))

include hβ in
theorem length_of_scalar {Y : Ω → ℝ}
    (hy : CriticalLength.InProbability Pstd (totals hp hs) Y)
    (hn : Pstd {x | Y x = 0} ≠ 1)
    (hd : separated (fun i => nearLength (hp i) (hs i))) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (hp i) (hs i)) V ∧
      (∀ᵐ x ∂Pstd, ((finite (V x)).mass:ℝ) = Y x) ∧
      ∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure := by
  obtain ⟨M,hm,ht,hr⟩ := scalar_to_measure hp hs hβ hy
  let V := convertLength ∘ M
  have hv : Measurable V := convert_meas.comp hm
  have he : ∀ᵐ x ∂Pstd, ((finite (V x)).mass:ℝ) = Y x := by
    filter_upwards [hr] with x hx
    exact (convert_mass _).trans (record_total hx)
  have ha : ∀ᵐ x ∂Pstd, finite (V x) ≠ 0 := by
    filter_upwards [he,scalar_positive hp hs hy hn] with x hx hx'
    intro h
    rw [← hx,h] at hx'
    simp at hx'
  have hl : CriticalLength.InProbability Pstd (fun i => nearLength (hp i) (hs i)) V := by
    intro u hu
    obtain ⟨v,hv',ht'⟩ := ht u hu
    refine ⟨v,hv',?_⟩
    filter_upwards [ht'] with x hx
    simpa only [Function.comp_def,convert_scaled,V] using (convert_cont.tendsto _).comp hx
  exact ⟨V,hv,hl,he,ha.and (diffuse_of_separated (length_measurable hp hs) hv hl ha hd)⟩

include hβ in
theorem endpoint_from_scalar (A : SmoothBasis) {Y : Ω → ℝ}
    (hy : CriticalLength.InProbability Pstd (totals hp hs) Y)
    (hn : Pstd {x | Y x = 0} ≠ 1)
    (he : separated (fun i => nearLength (hp i) (hs i)))
    {μ : ProbabilityMeasure Chart}
    (hd : Tendsto (fun i => combined A localCode (nearChart (hp i) (hs i))) atTop (𝓝 μ)) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (hp i) (hs i)) V ∧
      (∀ᵐ x ∂Pstd, ((finite (V x)).mass:ℝ) = Y x) ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) ∧
    ∃ (ν : ProbabilityMeasure Chart) (c : ℝ), 0 < c ∧
      μ = combined A localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => nearChart (hp i) (hs i)) atTop (𝓝 ν) ∧
      Tendsto (fun i => diskConstant (hp i) (hs i) * (criticalScale (β i) : ℝ) ^
        (2 * boundaryCharge (β i) / β i)) atTop (𝓝 c) ∧
      DiskConclusions target 2 c ν (decoder A 2 2 V) ∧
      TranslationTail.Formula (modesLaw 2 ν).toMeasure (MobiusChart.second target) 2 2 (-1) := by
  obtain ⟨V,hv,hl,hm,hg⟩ := length_of_scalar hp hs hβ hy hn he
  exact ⟨V,hv,hl,hm,hg,endpoint_of_limits hp hs hβ A hv hg hl hd⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpMass -/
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
local instance bCountPalmSharpMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpMass : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpMass : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem grid_linear (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/64 →
      (∫⁻ x in goodGrid m, sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤ ENNReal.ofReal (2-a) * C := by
  obtain ⟨C,hf,hc⟩ := survival_linear m
  refine ⟨C,hf,fun {a} ha hb hd => ?_⟩
  let F := (goodRoot m (2-a)).indicator (1 : B × Ω → ℝ≥0∞)
  have hh : (∫⁻ z, ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd ∂mCircle) ≤ ENNReal.ofReal (2-a)*C := by
    refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (2-a)*C ∂mCircle)
      (lintegral_mono ?_) (by simp)
    intro z
    refine le_trans ?_ (hc z _ (sub_pos.mpr hb) hd)
    rw [← lintegral_indicator_one (readAt_meas z (survive_meas m (2-a)))]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases h : readAt z x ∈ survive m (2-a)
    · unfold F
      rw [indicator_of_mem ((goodRoot_seen _ _ _ _).mpr h),indicator_of_mem (mem_preimage.mpr h)]
      exact le_rfl
    · unfold F
      rw [indicator_of_notMem (mt (goodRoot_seen _ _ _ _).mp h)]
      exact zero_le _
  have hm : Measurable F := measurable_one.indicator (goodRoot_meas m _)
  rw [← netProbes.rooted_integral ha hb hm] at hh
  rw [← lintegral_indicator (goodGrid_meas m)]
  refine (lintegral_mono ?_).trans hh
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx]
    have he (z : B) : F (netProbes.cleared a 1 (x,z)) = 1 :=
      indicator_of_mem (goodRoot_clear ha hb hx z) _
    simp only [he,lintegral_const,one_mul,sizeOfChaos,le_refl]
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem scaled_grid_bound (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/64 →
      (∫⁻ x in goodGrid m, sizeOfChaos (scaledChaos ha hb) x ∂Pstd) ≤ C := by
  obtain ⟨C,hf,hc⟩ := grid_linear m
  refine ⟨C,hf,fun {a} ha hb hd => ?_⟩
  change (∫⁻ x in goodGrid m, (criticalScale a:ℝ≥0∞) *
    sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (sub_measurable_limit ha hb))]
  refine (mul_le_mul_of_nonneg_left (hc ha hb hd) (zero_le _)).trans ?_
  have hp := sub_pos.mpr hb
  rw [← mul_assoc,show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_of_le_one_left (zero_le _)
  apply ENNReal.ofReal_le_one.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpTight -/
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
local instance bCountPalmSharpTight : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpTight : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpTight : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpTight : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem outside_grid : Tendsto (fun m => Pstd (goodGrid m)ᶜ) atTop (𝓝 0) := by
  have hm : Antitone (fun m => (goodGrid m)ᶜ) := fun _ _ h => compl_subset_compl.mpr (grid_mono h)
  have ht := tendsto_measure_iInter_atTop (μ := Pstd)
    (fun m => (goodGrid_meas m).compl.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have he : Pstd (⋂ m, (goodGrid m)ᶜ) = 0 := by
    apply measure_mono_null _ (ae_iff.mp goodGrid_ae)
    exact fun x hx h => h.elim (fun i hi => (mem_iInter.mp hx i) hi)
  rw [he] at ht
  exact ht

theorem scaled_tight {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/64 →
      Pstd {x | (N:ℝ≥0∞) ≤ sizeOfChaos (scaledChaos ha hb) x} ≤ ε := by
  have hp : 0 < ε/2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp outside_grid _ hp).exists
  obtain ⟨C,hf,hc⟩ := scaled_grid_bound m
  obtain ⟨N,_,hn⟩ := ENNReal.exists_nat_pos_mul_gt hp.ne' hf
  refine ⟨N,fun {a} ha hb hd => ?_⟩
  let f := sizeOfChaos (scaledChaos ha hb)
  let E := {x | (N:ℝ≥0∞) ≤ f x}
  have he : MeasurableSet E := measurableSet_le measurable_const (size_meas (scaled_meas ha hb))
  have hbound := (mul_meas_ge_le_lintegral (μ := (Pstd).restrict (goodGrid m))
    (size_meas (scaled_meas ha hb)) (N:ℝ≥0∞)).trans (hc ha hb hd)
  have ht : Pstd (E ∩ goodGrid m) ≤ ε/2 := by
    rw [← Measure.restrict_apply he]
    exact le_of_not_gt fun h => hn.not_ge ((mul_le_mul_of_nonneg_left h.le (zero_le _)).trans hbound)
  have hi : E ⊆ E ∩ goodGrid m ∪ (goodGrid m)ᶜ :=
    fun x h => (em (x ∈ goodGrid m)).imp_left fun hx => ⟨h,hx⟩
  exact (measure_mono hi).trans ((measure_union_le _ _).trans
    ((add_le_add ht hm).trans (ENNReal.add_halves _).le))

theorem below_critical_scale {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (h : Tendsto a atTop (𝓝 2)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun i => (d i:ℝ) * (2-a i)) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd (fun i x => d i • sub_limit (ha i) (hb i) x) (fun _ => 0) := by
  apply vanish_of_grid
  · intro i
    suffices Measurable (fun x => ((d i • sub_limit (ha i) (hb i) x : FiniteMeasure B) : Measure B)) from
      this.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hu := (Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp (sub_measurable_limit (ha i) (hb i)))
    exact (measurable_const (a := (d i:ℝ≥0∞))).mul hu
  intro m
  obtain ⟨C,hf,hc⟩ := grid_linear m
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hd) (Or.inr hf)
  rw [ENNReal.ofReal_zero,zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [h.eventually (le_mem_nhds (by norm_num : (2:ℝ)-1/64 < 2))] with i hi
  change (∫⁻ x in goodGrid m, (d i:ℝ≥0∞) * sizeOfChaos (sub_limit (ha i) (hb i)) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (sub_measurable_limit _ _)),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc _ _ (by linarith)) (zero_le _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
