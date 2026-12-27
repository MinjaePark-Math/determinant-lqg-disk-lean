import DiskDet.PalmJoinTail

/-! ## PalmJoinUniform -/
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
local instance bCountPalmJoinUniform : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinUniform : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinUniform : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinUniform : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem mixed_near (m : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {a b : ℝ}, a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 →
      shellGram m N a b ≤ ε := by
  obtain ⟨rate,hR,h⟩ := joined_cap m
  filter_upwards [h,hR.eventually (gt_mem_nhds hε)] with N hn he a b ha hb ha' hb'
  have hf : (criticalScale a:ℝ≥0∞) * criticalScale b ≠ ∞ := by finiteness
  rw [shellGram,← lintegral_const_mul' _ _ hf]
  refine le_trans (b := ∫⁻ _ : B, rate N ∂mCircle) ?_ (by simpa using he.le)
  apply lintegral_mono
  intro w
  dsimp only
  rw [← lintegral_const_mul' _ _ hf]
  exact hn w ha hb ha' hb'

theorem mixed_bound (m : ℕ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ {a b : ℝ},
    a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 → gram m a b ≤ c := by
  obtain ⟨N,hN⟩ := (mixed_near m 1 zero_lt_one).exists
  obtain ⟨C,hC,h⟩ := far_bound m N
  refine ⟨1+C,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hC⟩,?_⟩
  intro a b ha hb ha' hb'
  rw [gram_split m N]
  apply add_le_add (hN ha hb ha' hb')
  refine le_trans (lintegral_mono (μ := mCircle.prod mCircle) (h ha hb ha' hb')) ?_
  simp

theorem scaled_uniform (ε τ : ℝ≥0∞) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    2-a ≤ 1/64 → 2-b ≤ 1/64 →
    Pstd {x | τ ≤ capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N} ≤ ε := by
  have hp : 0 < ε/2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp outside_wall _ hp).exists
  filter_upwards [mixed_near m (τ*(ε/2)) (ENNReal.mul_pos hτ.ne' hp.ne')] with N hn a b ha hb hc hd hl he
  let E := {x | τ ≤ capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N}
  have hf := capPairs_meas (scaled_meas ha hb) (scaled_meas hc hd) N
  have hs : MeasurableSet E := measurableSet_le measurable_const hf
  have hh : Pstd (E ∩ underWall m) ≤ ε/2 := by
    rw [← Measure.restrict_apply hs]
    have hu := (mul_meas_ge_le_lintegral (μ := (Pstd).restrict (underWall m))
      hf τ).trans ((cap_gram ha hb hc hd m N).trans (hn hb hd hl he))
    by_cases ht : τ = ∞
    · subst τ
      have hg : E = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have hq : capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N ≠ ∞ := by
          unfold capPairs
          exact measure_ne_top _ _
        exact hq (top_unique hx)
      rw [hg,measure_empty]
      exact zero_le _
    have hu' := mul_le_mul_of_nonneg_left hu (zero_le τ⁻¹)
    rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hτ.ne' ht,one_mul,one_mul] at hu'
  have hi : E ⊆ E ∩ underWall m ∪ (underWall m)ᶜ :=
    fun x h => (em (x ∈ underWall m)).imp_left fun k => ⟨h,k⟩
  exact (measure_mono hi).trans ((measure_union_le _ _).trans
    ((add_le_add hh hm).trans (ENNReal.add_halves _).le))


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinChance -/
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
local instance bCountPalmJoinChance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinChance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinChance : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinChance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem wall_second {a : ℝ} (ha : 0 < a) (hb : a < 2) (m : ℕ) :
    ∫ x, wallValue ha hb m x ^ 2 ∂Pstd = (gram m a a).toReal := by
  rw [gram_eq ha hb ha hb,← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (wallValue_pos ha hb m x) (wallValue_pos ha hb m x))
    ((wallValue_meas ha hb m).mul (wallValue_meas ha hb m)).aestronglyMeasurable]
  simp only [sq]

theorem positive_chance : ∃ δ : ℝ, 0 < δ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2),
    2-a ≤ 1/64 → δ ≤ (Pstd).real {x | 1/8 ≤ wallValue ha hb 5 x} := by
  obtain ⟨c,hc,h⟩ := mixed_bound 5
  let A := 16*(c.toReal+1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨1/16/A,by positivity,?_⟩
  intro a ha hb hd
  have hl : 3 ≤ a+a := by linarith
  let f := wallValue ha hb 5
  let E := {x | 1/8 ≤ f x}
  have hE : MeasurableSet E := measurableSet_le measurable_const (wallValue_meas ha hb 5)
  have h₂ := wall_two ha hb 5 hl
  have hi : Integrable (fun x => f x ^ 2) Pstd := h₂.integrable_sq
  have hm : 1/4 ≤ ∫ x, f x ∂Pstd := by
    simpa only [integral_congr_ae (wall_rep ha hb 5 hl)] using mean_wall ha hb hl
  have hu : (∫ x, f x ^ 2 ∂Pstd) ≤ c.toReal :=
    (wall_second ha hb 5).le.trans (ENNReal.toReal_mono hc (h hb hb hd hd))
  have hpoint (x : Ω) : f x ≤ 1/8 + E.indicator (fun _ => A) x + f x ^ 2 / A := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      by_cases hy : f x ≤ A
      · linarith [div_nonneg (sq_nonneg (f x)) hA.le]
      have hj : f x ≤ f x ^ 2 / A := (le_div_iff₀ hA).mpr (by nlinarith)
      linarith
    rw [indicator_of_notMem hx]
    have he : f x < 1/8 := lt_of_not_ge hx
    linarith [div_nonneg (sq_nonneg (f x)) hA.le]
  have hI : Integrable (E.indicator (fun _ => A)) Pstd := (integrable_const _).indicator hE
  have ht := hm.trans (integral_mono (h₂.integrable (by norm_num))
    (((integrable_const _).add hI).add (hi.div_const A)) hpoint)
  rw [integral_add' ((integrable_const _).add hI) (hi.div_const A),
    integral_add' (integrable_const _) hI,integral_const,show (Pstd).real univ = 1 by simp,one_smul,
    integral_indicator_const _ hE,smul_eq_mul,integral_div] at ht
  have hsmall : (∫ x, f x ^ 2 ∂Pstd) / A ≤ 1/16 := by
    apply (div_le_iff₀ hA).mpr
    unfold A
    linarith
  apply (div_le_iff₀ hA).mpr
  change 1/16 ≤ (Pstd).real E * A
  linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinPositive -/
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
local instance bCountPalmJoinPositive : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinPositive : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinPositive : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinPositive : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem scalar_nonzero (ht : Tendsto a atTop (𝓝 2)) {Y : Ω → ℝ}
    (hm : Measurable Y) (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  apply scalar_positive ha hb hy
  intro hn
  obtain ⟨δ,hδ,h⟩ := positive_chance
  obtain ⟨v,hv,hv'⟩ := hy id strictMono_id
  have hz : ∀ᵐ x ∂Pstd, Y x = 0 :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hm measurable_const)).mpr hn
  let E := fun i => {x | 1/8 ≤ wallValue (ha (v i)) (hb (v i)) 5 x}
  have he (i) : MeasurableSet (E i) := measurableSet_le measurable_const (wallValue_meas _ _ _)
  have hl : Tendsto (fun i => Pstd (E i)) atTop (𝓝 0) := by
    simp_rw [← lintegral_indicator_one (he _)]
    rw [← lintegral_zero (μ := Pstd)]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun i => measurable_one.indicator (he i))
      (fun i => ae_of_all _ fun x => by by_cases hs : x ∈ E i <;> simp [hs]) (by simp)
    filter_upwards [hz,hv'] with x hx hx'
    rw [hx] at hx'
    apply tendsto_const_nhds.congr'
    filter_upwards [hx'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hi
    exact (indicator_of_notMem (show x ∉ E i from
      not_le.mpr (lt_of_le_of_lt (wall_le_total ha hb 5 (v i) x) hi)) _).symm
  have hg : δ ≤ (0:ℝ≥0∞).toReal := by
    apply ge_of_tendsto ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl)
    filter_upwards [(ht.comp hv.tendsto_atTop).eventually
      (le_mem_nhds (by norm_num : (2:ℝ)-1/64 < 2))] with i hi
    simp only [Function.comp_def] at hi
    exact h _ _ (by linarith)
  exact hδ.not_ge (by simpa using hg)

theorem positive_diffuse (ht : Tendsto a atTop (𝓝 2)) {Y : Ω → ℝ}
    (hm : Measurable Y) (hy : CriticalLength.InProbability Pstd (totals ha hb) Y) :
    ∃ V : Ω → FiniteMeasure B, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) V ∧
      ∀ᵐ x ∂Pstd, weightIntegral (V x) = Y x ∧ 0 < Y x ∧ NoAtoms (V x).toMeasure := by
  obtain ⟨V,hV,hl,hr⟩ := scalar_to_measure ha hb ht hy
  refine ⟨V,hV,hl,?_⟩
  filter_upwards [hr,scalar_nonzero ha hb ht hm hy,
    diffuse_gram ha hb (joined_thin hb ht) hl] with x hx hp hd
  exact ⟨record_total hx,hp,hd⟩

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinLength -/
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
local instance bCountPalmJoinLength : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinLength : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinLength : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinLength : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem joined_length (ht : Tendsto a atTop (𝓝 2))
    (ho : ∀ m, offLimit m a) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) := by
  have hd := joined_thin hb ht
  obtain ⟨Y,_,hy,_,hp⟩ := scalar_gram ha hb ht (fun m => gram_from_away ha hb m ht (ho m) (hd m))
  obtain ⟨M,hm,hl,hr⟩ := scalar_to_measure ha hb ht hy
  refine ⟨convertLength ∘ M,convert_meas.comp hm,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,h⟩ := hl u hu
    refine ⟨v,hv,?_⟩
    filter_upwards [h] with x hx
    simpa only [Function.comp_def,convert_scaled] using (convert_cont.tendsto _).comp hx
  filter_upwards [hr,hp,diffuse_gram ha hb hd hl] with x hx hx' hμ
  refine ⟨?_,convert_diffuse _⟩
  intro h
  have he : ((finite ((convertLength ∘ M) x)).mass:ℝ) = Y x :=
    (convert_mass _).trans (record_total hx)
  rw [← he,h] at hx'
  simp at hx'

theorem joined_endpoint (ht : Tendsto a atTop (𝓝 2))
    (ho : ∀ m, offLimit m a)
    (A : SmoothBasis) {μ : ProbabilityMeasure Chart}
    (hc : Tendsto (fun i => combined A localCode (nearChart (ha i) (hb i))) atTop (𝓝 μ)) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) ∧
    ∃ (ν : ProbabilityMeasure Chart) (c : ℝ), 0 < c ∧
      μ = combined A localCode ν ∧ (∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1) ∧
      Tendsto (fun i => nearChart (ha i) (hb i)) atTop (𝓝 ν) ∧
      Tendsto (fun i => diskConstant (ha i) (hb i) * (criticalScale (a i) : ℝ) ^
        (2 * boundaryCharge (a i) / a i)) atTop (𝓝 c) ∧
      DiskConclusions target 2 c ν (decoder A 2 2 V) ∧
      TranslationTail.Formula (modesLaw 2 ν).toMeasure (MobiusChart.second target) 2 2 (-1) := by
  obtain ⟨V,hv,hl,hm⟩ := joined_length ha hb ht ho
  exact ⟨V,hv,hl,hm,endpoint_of_limits ha hb ht A hv hm hl hc⟩


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinOrder -/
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
local instance bCountPalmJoinOrder : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinOrder : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinOrder : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinOrder : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

theorem smooth_event [Countable J] (A : Ensemble P J) (D : Finset J) (b : J → ℝ) :
    Tendsto (fun n => ∫ x, smooth D n b (A.val x) ∂P)
      atTop (𝓝 (P.real (A.val ⁻¹' belowOn D b))) := by
  rw [← integral_indicator_one (A.meas (below_meas D b))]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ?_) (integrable_const _)
  · intro n
    filter_upwards with x
    have h := smooth_mem D n b (A.val x)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  · filter_upwards with x
    have he : (A.val ⁻¹' belowOn D b).indicator (1 : S → ℝ) x =
        (belowOn D b).indicator (1 : (J → ℝ) → ℝ) (A.val x) := by
      by_cases hx : A.val x ∈ belowOn D b
      · rw [indicator_of_mem (mem_preimage.mpr hx),indicator_of_mem hx]
        rfl
      rw [indicator_of_notMem (mt mem_preimage.mp hx),indicator_of_notMem hx]
    rw [he]
    exact smooth_limit D b _
  have h : Measurable (smooth D n b) := by unfold smooth charge;fun_prop
  exact (h.comp A.meas).aestronglyMeasurable

theorem finite_order [Countable J] (A : Ensemble P J) (Z : Ensemble Q J)
    (h : ∀ k j, A.cov k j ≤ Z.cov k j) (he : ∀ j, Z.cov j j = A.cov j j)
    (D : Finset J) (b : J → ℝ) :
    P (A.val ⁻¹' belowOn D b) ≤ Q (Z.val ⁻¹' belowOn D b) := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  refine le_of_tendsto_of_tendsto' (smooth_event A D b) (smooth_event Z D b) fun n => ?_
  simpa only [mul_zero,sub_zero] using
    ensemble_compare A Z 0 h (fun j => sub_eq_zero.mpr (he j)) D n b

def orthant (b : J → ℝ) := {y : J → ℝ | ∀ i, y i ≤ b i}

theorem orthant_meas [Countable J] (b : J → ℝ) : MeasurableSet (orthant b) := by
  simp only [orthant,setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

theorem orthant_limit (A : Ensemble P Twig) (b : Twig → ℝ) :
    Tendsto (fun n => P (A.val ⁻¹' belowOn (stages n) b)) atTop
      (𝓝 (P (A.val ⁻¹' orthant b))) := by
  let E := fun n => A.val ⁻¹' belowOn (stages n) b
  have hh : (⋂ n, E n) = A.val ⁻¹' orthant b := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h i => h (i.1+1) i (by simp [stages]),fun h _ i _ => h i⟩
  have hm : Antitone E := by
    intro i j hij x hx k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_product.mp hk
    exact hx k (Finset.mem_product.mpr ⟨Finset.range_mono hij hk,hk'⟩)
  rw [← hh]
  exact tendsto_measure_iInter_atTop (μ := P)
    (fun n => (A.meas (below_meas (stages n) b)).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩

theorem orthant_order (A : Ensemble P Twig) (Z : Ensemble Q Twig)
    (h : ∀ k j, A.cov k j ≤ Z.cov k j) (he : ∀ j, Z.cov j j = A.cov j j)
    (b : Twig → ℝ) :
    P (A.val ⁻¹' orthant b) ≤ Q (Z.val ⁻¹' orthant b) :=
  le_of_tendsto_of_tendsto' (orthant_limit A b) (orthant_limit Z b)
    (fun n => finite_order A Z h he (stages n) b)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinBuffer -/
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
local instance bCountPalmJoinBuffer : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinBuffer : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinBuffer : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinBuffer : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

def singleNoise {v : ℂ} (hv : ‖v‖ < 1) : Ensemble Pstd Twig :=
  samples (fun _ => v) (fun _ => hv)

def wingNoise {v : ℂ} (hv : ‖v‖ < 1) (r : Bool) : Ensemble Pstd Twig :=
  samples (fun j => if j.2 = r then v else 0) (fun j => by by_cases h : j.2 = r <;> simp [h,hv])

def splitNoise {v : ℂ} (hv : ‖v‖ < 1) : Ensemble ((Pstd).prod Pstd) Twig :=
  (wingNoise hv false).add (wingNoise hv true)

theorem split_cov {v : ℂ} (hv : ‖v‖ < 1) (i j : Twig) :
    (splitNoise hv).cov i j = if i.2 = j.2 then K v v else 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [splitNoise,Ensemble.add,wingNoise,samples,K]

theorem split_val {v : ℂ} (hv : ‖v‖ < 1) {x y : Ω} (hx : x ∉ exceptional)
    (hy : y ∉ exceptional) (i : Twig) :
    (splitNoise hv).val (x,y) i = if i.2 then obs v y else obs v x := by
  have hx' : obs 0 x = 0 := by rw [obs_eq hx (by simp),field_zero]
  have hy' : obs 0 y = 0 := by rw [obs_eq hy (by simp),field_zero]
  rcases i with ⟨i,_|_⟩ <;> simp [splitNoise,Ensemble.add,wingNoise,samples,hx',hy']

def crossOrder (A : Ensemble P Twig) (Z : Ensemble Q Twig) (c : ℝ) :=
  (∀ i j, i.2 = j.2 → A.cov i j = Z.cov i j) ∧
  (∀ i j, i.2 ≠ j.2 → A.cov i j ≤ Z.cov i j + c)

theorem buffered_order (A : Ensemble P Twig) (Z : Ensemble Q Twig)
    {v : ℂ} (hv : ‖v‖ < 1) (h : crossOrder A Z (K v v)) (b : Twig → ℝ) :
    (P.prod ((Pstd).prod Pstd)) ((A.add (splitNoise hv)).val ⁻¹' orthant b) ≤
      (Q.prod Pstd) ((Z.add (singleNoise hv)).val ⁻¹' orthant b) := by
  apply orthant_order
  · intro i j
    change A.cov i j + (splitNoise hv).cov i j ≤ Z.cov i j + K v v
    rw [split_cov]
    by_cases he : i.2 = j.2
    · rw [if_pos he,h.1 i j he]
    rw [if_neg he,add_zero]
    exact h.2 i j he
  intro i
  change Z.cov i i + K v v = A.cov i i + (splitNoise hv).cov i i
  rw [split_cov,if_pos rfl,h.1 i i rfl]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinTransfer -/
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
local instance bCountPalmJoinTransfer : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinTransfer : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinTransfer : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinTransfer : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

def orthProb (A : Ensemble P Twig) (b : Twig → ℝ) (h : ℝ) :=
  P (A.val ⁻¹' orthant (fun i => b i + h))

omit [IsProbabilityMeasure P] in
theorem orth_mono (A : Ensemble P Twig) (b : Twig → ℝ) :
    Monotone (orthProb A b) := by
  intro x y h
  exact measure_mono fun s hs i => (hs i).trans (by dsimp;linarith)

def bufferProb (v : ℂ) (δ : ℝ) := Pstd {x | obs v x ≤ δ}

theorem buffer_bound (A : Ensemble P Twig) (Z : Ensemble Q Twig)
    {v : ℂ} (hv : ‖v‖ < 1) (h : crossOrder A Z (K v v))
    (b : Twig → ℝ) (t δ : ℝ) :
    orthProb A b t * (bufferProb v δ)^2 ≤
      ∫⁻ x, orthProb Z b (t+δ-obs v x) ∂Pstd := by
  let f := fun i => b i + (t+δ)
  have he : (Q.prod Pstd) ((Z.add (singleNoise hv)).val ⁻¹' orthant f) =
      ∫⁻ x, orthProb Z b (t+δ-obs v x) ∂Pstd := by
    rw [Measure.prod_apply_symm ((Z.add (singleNoise hv)).meas (orthant_meas f))]
    refine lintegral_congr fun x => ?_
    unfold orthProb
    congr 1
    ext y
    change (∀ i, Z.val y i + obs v x ≤ b i + (t+δ)) ↔
      (∀ i, Z.val y i ≤ b i + (t+δ-obs v x))
    exact forall_congr' fun i => by constructor <;> intro hi <;> linarith
  rw [← he]
  refine le_trans ?_ (buffered_order A Z hv h f)
  rw [orthProb,sq,bufferProb,← Measure.prod_prod,← Measure.prod_prod]
  apply measure_mono_ae
  have hr : ∀ᵐ p ∂((Pstd).prod Pstd), p.1 ∉ exceptional ∧ p.2 ∉ exceptional :=
    (Measure.quasiMeasurePreserving_fst.ae regular_ae).and
      (Measure.quasiMeasurePreserving_snd.ae regular_ae)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hr] with p hp
  rintro ⟨hu,hx,hy⟩ i
  change A.val p.1 i + (splitNoise hv).val (p.2.1,p.2.2) i ≤ b i + (t+δ)
  rw [split_val hv hp.1 hp.2]
  have hh : A.val p.1 i ≤ b i + t := hu i
  have hm : obs v p.2.1 ≤ δ := hx
  have hn : obs v p.2.2 ≤ δ := hy
  split <;> linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinBias -/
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
local instance bCountPalmJoinBias : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinBias : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinBias : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinBias : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def shiftCoord (A : Ensemble P J) (j : J) (s : ℝ) (y : J → ℝ) (k : J) :=
  y k + s*A.cov k j

omit [IsProbabilityMeasure P] in
theorem one_bias (A : Ensemble P J) (j : J) (s : ℝ) (F : (J → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, HalfPlane.tilt s (A.cov j j) (A.val x j) * F (A.val x) ∂P) =
      ∫⁻ x, F (shiftCoord A j s (A.val x)) ∂P :=
  A.tilt j s (fun p => F p.1) (hF.comp measurable_fst)

def pairVar (A : Ensemble P J) (i j : J) :=
  A.cov i i + A.cov j j + 2*A.cov i j

def movePair (A : Ensemble P J) (i j : J) (s : ℝ) (y : J → ℝ) (k : J) :=
  y k + s*(A.cov k i + A.cov k j)

omit [IsProbabilityMeasure P] in
theorem two_bias (A : Ensemble P J) (i j : J) (s : ℝ) (F : (J → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, HalfPlane.tilt s (pairVar A i j) (A.val x i + A.val x j) * F (A.val x) ∂P) =
      ∫⁻ x, F (movePair A i j s (A.val x)) ∂P := by
  let G := fun y => HalfPlane.tilt s (A.cov i i) (y i - s*A.cov i j) * F y
  have hG : Measurable G := by
    unfold G HalfPlane.tilt
    fun_prop
  have h : Measurable (shiftCoord A j s) :=
    measurable_pi_lambda _ fun k => (measurable_pi_apply _).add_const _
  have he (y : J → ℝ) : HalfPlane.tilt s (pairVar A i j) (y i + y j) * F y =
      HalfPlane.tilt s (A.cov j j) (y j) * G y := by
    unfold G HalfPlane.tilt pairVar
    rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    ring_nf
  simp_rw [he]
  rw [one_bias A j s G hG]
  have hr (y : J → ℝ) : G (shiftCoord A j s y) =
      HalfPlane.tilt s (A.cov i i) (y i) * (F ∘ shiftCoord A j s) y := by
    simp [G,shiftCoord]
  simp_rw [hr]
  rw [one_bias A i s _ (hF.comp h)]
  refine lintegral_congr fun x => congrArg F ?_
  funext k
  simp only [shiftCoord,movePair]
  ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinConvex -/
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
local instance bCountPalmJoinConvex : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinConvex : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinConvex : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinConvex : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem convex_bias {t V : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hV : 0 ≤ V) (x : ℝ) :
    HalfPlane.tilt (-t) V x ≤ 1 + ENNReal.ofReal (t * exp (V/2)) * HalfPlane.tilt (-1) V x := by
  have hh := convexOn_exp.2 (mem_univ (-x)) (mem_univ (0:ℝ)) ht (sub_nonneg.mpr hu)
    (show t + (1-t) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at hh
  unfold HalfPlane.tilt
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num)
    (by positivity),mul_assoc,← exp_add] 
  apply ENNReal.ofReal_le_ofReal
  rw [show V/2+(-1*x - (-1)^2*V/2) = -x by ring]
  refine le_trans (exp_le_exp.mpr (show -t*x - (-t)^2*V/2 ≤ t*(-x) from ?_)) ?_
  · nlinarith [mul_nonneg (sq_nonneg t) hV]
  linarith

def pushedProb (A : Ensemble P Twig) (i j : Twig) (b : Twig → ℝ) (s : ℝ) :=
  P ((fun x => movePair A i j s (A.val x)) ⁻¹' orthant b)

omit [IsProbabilityMeasure P] in
theorem pushed_eq (A : Ensemble P Twig) (i j : Twig) (b : Twig → ℝ) (s : ℝ) :
    pushedProb A i j b s = ∫⁻ x, HalfPlane.tilt s (pairVar A i j) (A.val x i + A.val x j) *
      (orthant b).indicator (1 : (Twig → ℝ) → ℝ≥0∞) (A.val x) ∂P := by
  rw [two_bias A i j s _ (measurable_one.indicator (orthant_meas b))]
  have hh : Measurable (fun x => movePair A i j s (A.val x)) :=
    measurable_pi_lambda _ fun k => ((measurable_pi_apply k).comp A.meas).add_const _
  rw [pushedProb,← lintegral_indicator_one (hh (orthant_meas b))]
  apply lintegral_congr
  intro x
  by_cases hx : movePair A i j s (A.val x) ∈ orthant b
  · rw [indicator_of_mem (show x ∈ (fun x => movePair A i j s (A.val x)) ⁻¹' orthant b from hx),indicator_of_mem hx];rfl
  rw [indicator_of_notMem (show x ∉ (fun x => movePair A i j s (A.val x)) ⁻¹' orthant b from hx),indicator_of_notMem hx]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinStep -/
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
local instance bCountPalmJoinStep : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinStep : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinStep : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinStep : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem pushed_small (A : Ensemble P Twig) (i j : Twig) (b : Twig → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hV : 0 ≤ pairVar A i j) :
    pushedProb A i j b (-t) ≤ pushedProb A i j b 0 +
      ENNReal.ofReal (t * exp (pairVar A i j/2)) * pushedProb A i j b (-1) := by
  let f := fun x => (orthant b).indicator (1 : (Twig → ℝ) → ℝ≥0∞) (A.val x)
  have hf : Measurable f := (measurable_one.indicator (orthant_meas b)).comp A.meas
  rw [pushed_eq,pushed_eq,pushed_eq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he (x : ℝ) : HalfPlane.tilt 0 (pairVar A i j) x = 1 := by simp [HalfPlane.tilt]
  simp_rw [he,one_mul]
  rw [← lintegral_add_left hf]
  apply lintegral_mono
  intro x
  dsimp only
  have hh := mul_le_mul_of_nonneg_right (convex_bias ht hu hV (A.val x i + A.val x j))
    (zero_le (f x))
  rw [add_mul,one_mul,mul_assoc] at hh
  exact hh

omit [IsProbabilityMeasure P] in
theorem orth_step (A : Ensemble P Twig) (i j : Twig) (b : Twig → ℝ) (u D : ℝ)
    (hV : 0 ≤ pairVar A i j)
    (hlo : ∀ k, u ≤ A.cov k i + A.cov k j) (hhi : ∀ k, A.cov k i + A.cov k j ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (r : ℝ) :
    orthProb A b (r+t*u) ≤ orthProb A b r +
      ENNReal.ofReal (t * exp (pairVar A i j/2)) * orthProb A b (r+D) := by
  let f := fun k => b k + r
  refine le_trans ?_ ((pushed_small A i j f ht hu hV).trans ?_)
  · apply measure_mono
    intro x hx k
    have h : A.val x k ≤ b k + (r+t*u) := hx k
    change A.val x k + -t*(A.cov k i + A.cov k j) ≤ b k + r
    linarith [mul_le_mul_of_nonneg_left (hlo k) ht]
  apply add_le_add
  · exact measure_mono fun x hx k => by simpa [movePair,f] using hx k
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply measure_mono
  intro x hx k
  have h : A.val x k + -1*(A.cov k i + A.cov k j) ≤ b k + r := hx k
  change A.val x k ≤ b k + (r+D)
  linarith [hhi k]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinAnchor -/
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
local instance bCountPalmJoinAnchor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinAnchor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinAnchor : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinAnchor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def pairRay (w z : B) : Ensemble Pstd Twig :=
  samples (fun i => pt (i.1+1) (if i.2 then z else w)) (fun _ => pt_lt _ _)

def pairWall (w z : B) (a b : ℝ) (i : Twig) :=
  let v := pt (i.1+1) (if i.2 then z else w)
  2 * (↑(i.1+1) : ℝ) - b/2*K v (ray 1 z) - a/2*K v (ray 1 w)

def anchor := 2 - 2 * log 2

theorem anchor_pos : 0 < anchor := by
  unfold anchor
  linarith [log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]

theorem log_floor (w z : B) (i j : ℕ) : -2 * log 2 ≤ K (pt i w) (pt j z) := by
  have hh := norm_sub_le (1:ℂ) (pt i w * conj (pt j z))
  have hg := norm_sub_norm_le (1:ℂ) (pt i w * conj (pt j z))
  rw [norm_one,norm_mul,Complex.norm_conj] at hh hg
  have he := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (pt_lt i w) (pt_lt j z).le
  have hp : 0 < ‖1 - pt i w * conj (pt j z)‖ := by linarith
  apply mul_le_mul_of_nonpos_left (log_le_log hp (by linarith : ‖1 - pt i w * conj (pt j z)‖ ≤ 2))
  norm_num

theorem anchor_lower (w z : B) (k : Twig) :
    anchor ≤ (pairRay w z).cov k (0,false) + (pairRay w z).cov k (0,true) := by
  rcases k with ⟨i,r⟩
  have h (u : B) : 2 ≤ K (pt (i+1) u) (pt 1 u) := by
    rw [kernel_symm]
    simpa using ray_cov u (show 1 ≤ i+1 by omega)
  unfold anchor
  cases r
  · change _ ≤ K (pt (i+1) w) (pt 1 w) + K (pt (i+1) w) (pt 1 z)
    linarith [h w,log_floor w z (i+1) 1]
  change _ ≤ K (pt (i+1) z) (pt 1 w) + K (pt (i+1) z) (pt 1 z)
  linarith [h z,log_floor z w (i+1) 1]

theorem anchor_upper (w z : B) (k : Twig) :
    (pairRay w z).cov k (0,false) + (pairRay w z).cov k (0,true) ≤ 12 := by
  let u := if k.2 then z else w
  change K (pt (k.1+1) u) (pt 1 w) + K (pt (k.1+1) u) (pt 1 z) ≤ 12
  have h := K_le_time (k.1+1) 1 u w
  have h' := K_le_time (k.1+1) 1 u z
  norm_num at h h'
  linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinWall -/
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
local instance bCountPalmJoinWall : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinWall : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinWall : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinWall : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem anchor_variance (w z : B) :
    pairVar (pairRay w z) (0,false) (0,true) ∈ Set.Icc (0:ℝ) 24 := by
  have he : (pairRay w z).cov (0,true) (0,false) = (pairRay w z).cov (0,false) (0,true) :=
    kernel_symm _ _
  unfold pairVar
  constructor
  · linarith [anchor_pos,anchor_lower w z (0,false),anchor_lower w z (0,true)]
  linarith [anchor_upper w z (0,false),anchor_upper w z (0,true)]

theorem pair_prob (w z : B) (a b : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    orthProb (pairRay w z) (pairWall w z a b) L = Pstd (crossEvent a b L L w z) := by
  apply measure_congr
  filter_upwards [regular_ae] with x hx
  have h0 (u : B) : crossPath a b w z u x 0 ≤ L+2*↑(0:ℕ) := by
    have he : pt 0 u = 0 := by simp [pt,radiusAt]
    simp [crossPath,pathAt,he,obs_eq hx (by simp : ‖(0:ℂ)‖ < 1),field_zero,K,hL]
  have he (i : ℕ) (r : Bool) :
      (pairRay w z).val x (i,r) ≤ pairWall w z a b (i,r) + L ↔
      crossPath a b w z (if r then z else w) x (i+1) ≤ L + 2*↑(i+1) := by
    simp only [pairRay,samples,pairWall,crossPath,pathAt]
    constructor <;> intro h <;> linarith
  apply propext
  constructor
  · intro h
    constructor
    · rintro (_|i)
      · exact h0 _
      exact (he i false).mp (h (i,false))
    rintro (_|i)
    · exact h0 _
    exact (he i true).mp (h (i,true))
  intro h
  rintro ⟨i,_|_⟩
  · exact (he i false).mpr (h.1 (i+1))
  exact (he i true).mpr (h.2 (i+1))

theorem pair_step (w z : B) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (r : ℝ) :
    orthProb (pairRay w z) (pairWall w z a b) (r+t*anchor) ≤
      orthProb (pairRay w z) (pairWall w z a b) r +
        ENNReal.ofReal (t * exp 12) * orthProb (pairRay w z) (pairWall w z a b) (r+12) := by
  refine (orth_step (pairRay w z) (0,false) (0,true) _ anchor 12 (anchor_variance _ _).1
    (anchor_lower _ _) (anchor_upper _ _) ht hu r).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [(anchor_variance w z).2])) ht)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
