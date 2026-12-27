import DiskDet.PalmSharpFirstMoment
import DiskDet.PalmSampling

/-! ## PalmSharpDomination -/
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
local instance bCountPalmSharpDomination : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDomination : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDomination : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDomination : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem grid_dominates (m : ℕ) {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {f : B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in goodGrid m, ∫⁻ z, f z ∂(scaledChaos ha hb x : Measure B) ∂Pstd) ≤
    ∫⁻ z, f z * massDensity m (2-a) z ∂mCircle := by
  let F := fun p : B × Ω => f p.1 * veil m (2-a) p
  have hm : Measurable F := (hf.comp measurable_fst).mul (veil_meas _ _)
  have he (z : B) : f z * massDensity m (2-a) z =
      (criticalScale a:ℝ≥0∞) * ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd := by
    have hx : Measurable (fun x => veil m (2-a) (netProbes.seen (x,z))) :=
      ((veil_meas _ _).comp netProbes.seen_meas).comp measurable_prodMk_right
    change _ = _ * ∫⁻ x, f z * veil m (2-a) (netProbes.seen (x,z)) ∂Pstd
    rw [lintegral_const_mul _ hx,mul_left_comm]
    simp_rw [veil_seen]
    rfl
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,← netProbes.rooted_integral ha hb hm,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,← lintegral_indicator (goodGrid_meas m)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx]
    have he' : (scaledChaos ha hb x : Measure B) =
        (criticalScale a : ℝ≥0∞) • (sub_limit ha hb x : Measure B) := rfl
    have h (z : B) : F (netProbes.cleared a 1 (x,z)) = f z := by
      unfold F
      rw [veil_full _ _ (goodRoot_clear ha hb hx z),mul_one]
      rfl
    dsimp only
    simp_rw [he',lintegral_smul_measure,h]
    exact le_rfl
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem grid_intensity (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2),
      d = 2-a → ∀ f : B → ℝ≥0∞, Measurable f →
      (∫⁻ x in goodGrid m, ∫⁻ z, f z ∂(scaledChaos ha hb x : Measure B) ∂Pstd) ≤
        (∫⁻ z, f z ∂mCircle) * C := by
  obtain ⟨C,hf,h⟩ := density_bounded m
  refine ⟨C,hf,?_⟩
  filter_upwards [h] with d hd a ha hb he f hm
  subst d
  rw [← lintegral_mul_const _ hm]
  exact (grid_dominates m ha hb hm).trans
    (lintegral_mono fun z => mul_le_mul_of_nonneg_left (hd z) (zero_le _))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpMoving -/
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
local instance bCountPalmSharpMoving : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpMoving : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpMoving : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpMoving : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hb : ∀ i, β i < 2) (hβ : Tendsto β atTop (𝓝 2))

include hβ in
theorem moving_test {f : ℕ → B → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hl : Tendsto (fun i => ∫⁻ z, f i z ∂mCircle) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun i => ∫⁻ x in goodGrid m, ∫⁻ z, f i z
      ∂(scaledChaos (hp i) (hb i) x : Measure B) ∂Pstd) atTop (𝓝 0) := by
  obtain ⟨C,hf',h⟩ := grid_intensity m
  have hd : Tendsto (fun i => 2-β i) atTop (𝓝 0) := by simpa using hβ.const_sub 2
  have ht : Tendsto (fun i => 2-β i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun i => sub_pos.mpr (hb i)⟩
  have he := ENNReal.Tendsto.mul_const hl (Or.inr hf')
  rw [zero_mul] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le _)
    ((ht.eventually h).mono fun i hi => hi (hp i) (hb i) rfl _ (hf i))

include hβ in
theorem moving_set {s : ℕ → Set B} (hs : ∀ i, MeasurableSet (s i))
    (hl : Tendsto (fun i => mCircle (s i)) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd
      (fun i x => (scaledChaos (hp i) (hb i) x).restrict (s i)) (fun _ => 0) := by
  apply vanish_of_grid
  · intro i
    suffices Measurable (fun x => (((scaledChaos (hp i) (hb i) x).restrict (s i)) : Measure B)) from
      this.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [FiniteMeasure.restrict_apply_measure _ _ ht]
    exact (Measure.measurable_coe (ht.inter (hs i))).comp
      (measurable_subtype_coe.comp (scaled_meas _ _))
  intro m
  have he := moving_test hp hb hβ (f := fun i => (s i).indicator (1 : B → ℝ≥0∞))
    (fun i => measurable_one.indicator (hs i)) (by simpa only [lintegral_indicator_one (hs _)] using hl) m
  simpa only [sizeOfChaos,FiniteMeasure.restrict_apply_measure _ _ MeasurableSet.univ,
    univ_inter,lintegral_indicator_one (hs _)] using he

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpContinuous -/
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
local instance bCountPalmSharpContinuous : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpContinuous : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpContinuous : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpContinuous : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem self_ray (i : ℕ) (u : B) :
    K (pt i u) (ray 1 u) = -2 * log (1-radiusAt i) := by
  rw [K,pt,ray,chord,mul_one,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,u.property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (r_lt i))]

theorem continuous_mask {x : Ω} (hx : x ∉ exceptional)
    (hh : InnerProductSpace.HarmonicOnNhd (field x) D) (m n : ℕ) :
    Continuous (fun z => alive m (underRay 2 x z) n) := by
  have hc (i : ℕ) : Continuous (fun z => underRay 2 x z i) := by
    have he : (fun z => underRay 2 x z i) =
        fun z => field x (pt i z) - 2/2*(-2*log (1-radiusAt i)) + -(2-2)*(i:ℝ) := by
      funext z
      change obs (pt i z) x - 2/2*K (pt i z) (ray 1 z) + -(2-2)*(i:ℝ) = _
      rw [obs_eq hx (pt_lt _ _),self_ray]
    rw [he]
    have hp : Continuous (fun z => field x (pt i z)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hh _ (mem_ball_zero_iff.mpr (pt_lt i z))).1.continuousAt.comp
        ((show Continuous (pt i) by unfold pt; fun_prop).continuousAt)
    exact (hp.sub continuous_const).add continuous_const
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [alive,gate]
    exact ih.min (continuous_const.max (continuous_const.sub (hc n)))

theorem permanent_at {m N : ℕ} {y : Ω} (h : ∀ i ≥ N, y i ≤ fence m i) :
    permanent m y = ENNReal.ofReal (alive m y N) := by
  have he (k : ℕ) (hk : N ≤ k) : alive m y k = alive m y N := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [alive,min_eq_left _]
      · exact ih
      exact (alive_le m y i).trans (le_max_of_le_right (by linarith [h i hi]))
  refine le_antisymm (iInf_le (fun i => ENNReal.ofReal (alive m y i)) N) (le_iInf fun i => ?_)
  apply ENNReal.ofReal_le_ofReal
  rcases le_total i N with hi|hi
  · exact alive_anti m y hi
  exact (he i hi).ge

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpTest -/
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
local instance bCountPalmSharpTest : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpTest : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpTest : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpTest : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem mask_test : ∀ᵐ x ∂Pstd, ∀ m : ℕ, ∃ f : B →ᵇ ℝ≥0,
    ∀ z, (f z : ℝ≥0∞) = rayWeight m 2 (x,z) := by
  filter_upwards [all_below,regular_ae,gaussian_field_ae] with x hx hr hg m
  obtain ⟨N,hN⟩ := hx
  let g : C(B,ℝ≥0) := ⟨fun z => (alive m (underRay 2 x z) N).toNNReal,
    continuous_real_toNNReal.comp (continuous_mask hr hg.2.1 m N)⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact g,fun z => ?_⟩
  change ENNReal.ofReal (alive m (underRay 2 x z) N) = permanent m (underRay 2 x z)
  apply Eq.symm
  apply permanent_at
  intro i hi
  change pathAt z x i - 2/2*K (pt i z) (ray 1 z) + -(2-2)*(i:ℝ) ≤ fence m i
  unfold fence
  linarith [hN z i hi,root_lower i z,slack_nonneg i,Nat.cast_nonneg (α := ℝ) m]

def maskedTotal (m : ℕ) (x : Ω) (μ : FiniteMeasure B) :=
  ∫⁻ z, rayWeight m 2 (x,z) ∂(μ : Measure B)

theorem masked_limit : ∀ᵐ x ∂Pstd, ∀ m : ℕ, ∀ {μ : ℕ → FiniteMeasure B} {ν : FiniteMeasure B},
    Tendsto μ atTop (𝓝 ν) →
    Tendsto (fun i => maskedTotal m x (μ i)) atTop (𝓝 (maskedTotal m x ν)) := by
  filter_upwards [mask_test] with x hx m μ ν h
  obtain ⟨f,hf⟩ := hx m
  have ht := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h f
  simp_rw [hf] at ht
  exact ht

theorem mass_agrees : ∀ᵐ x ∂Pstd, ∀ᶠ m : ℕ in atTop,
    ∀ μ : FiniteMeasure B, maskedTotal m x μ = (μ : Measure B) univ := by
  filter_upwards [confined_full] with x hx
  obtain ⟨M,hM⟩ := hx
  filter_upwards [eventually_ge_atTop M] with m hm μ
  have he (z : B) : rayWeight m 2 (x,z) = 1 := by
    apply weight_full (by norm_num)
    have hc : (M:ℝ) ≤ m := by exact_mod_cast hm
    rw [hM _ (by linarith)]
    exact mem_univ _
  simp only [maskedTotal,he,lintegral_const,one_mul]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpLocalLimit -/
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
local instance bCountPalmSharpLocalLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpLocalLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpLocalLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpLocalLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hb : ∀ i, β i < 2)

theorem local_mass_limit (m : ℕ) {V : Ω → FiniteMeasure B}
    (hv : CriticalLength.InProbability Pstd (fun i => scaledChaos (hp i) (hb i)) V) :
    CriticalLength.InProbability Pstd (fun i => localized m 2 univ (hp i) (hb i))
      (fun x => maskedTotal m x (V x)) := by
  intro u hu
  obtain ⟨v,hv',h⟩ := hv u hu
  refine ⟨v,hv',?_⟩
  filter_upwards [masked_limit,h] with x hx ht
  simp only [localized,Measure.restrict_univ]
  exact hx m ht

theorem local_mean_bound (hβ : Tendsto β atTop (𝓝 2)) (m : ℕ) {V : Ω → FiniteMeasure B}
    (hv : CriticalLength.InProbability Pstd (fun i => scaledChaos (hp i) (hb i)) V) :
    (∫⁻ x, maskedTotal m x (V x) ∂Pstd) ≤ ENNReal.ofReal (raySlope m/2) := by
  obtain ⟨v,hv',ht⟩ := local_mass_limit hp hb m hv id strictMono_id
  let f := fun i => localized m 2 univ (hp (v i)) (hb (v i))
  have hf (i : ℕ) : Measurable (f i) := localized_meas m 2 MeasurableSet.univ _ _
  have h := (fixed_first_moment m MeasurableSet.univ hp hb hβ).comp hv'.tendsto_atTop
  rw [measure_univ,mul_one] at h
  refine le_trans ?_ ((lintegral_liminf_le hf).trans h.liminf_eq.le)
  apply lintegral_mono_ae
  filter_upwards [ht] with x hx
  exact hx.liminf_eq.ge

theorem local_mean_limit (hβ : Tendsto β atTop (𝓝 2)) (m : ℕ) :
    Tendsto (fun i => ∫⁻ x, maskedTotal m x (scaledChaos (hp i) (hb i) x) ∂Pstd)
      atTop (𝓝 (ENNReal.ofReal (raySlope m/2))) := by
  simpa only [localized,Measure.restrict_univ,measure_univ,mul_one,maskedTotal] using
    fixed_first_moment m MeasurableSet.univ hp hb hβ

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpNoncollapse -/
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
local instance bCountPalmSharpNoncollapse : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpNoncollapse : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpNoncollapse : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpNoncollapse : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hb : ∀ i, β i < 2)

def smallContribution (m : ℕ) (K : ℝ≥0∞) (i : ℕ) (x : Ω) :=
  min K (localized m 2 univ (hp i) (hb i) x)

theorem scalar_of_retained {Y : Ω → ℝ}
    (hm : Measurable Y) (hy : CriticalLength.InProbability Pstd (totals hp hb) Y)
    (m : ℕ) {K : ℝ≥0∞} (hk : K ≠ ∞) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ᶠ i in atTop, c ≤ ∫⁻ x, smallContribution hp hb m K i x ∂Pstd) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  apply scalar_positive hp hb hy
  intro hn
  obtain ⟨v,hv,ht⟩ := hy id strictMono_id
  have he : ∀ᵐ x ∂Pstd, Y x = 0 := by
    exact (mem_ae_iff_prob_eq_one (show MeasurableSet {x | Y x = 0} from measurableSet_eq_fun hm measurable_const)).mpr hn
  have hl : Tendsto (fun i => ∫⁻ x, smallContribution hp hb m K (v i) x ∂Pstd)
      atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := Pstd)]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => K)
      (fun _ => measurable_const.min (localized_meas m 2 MeasurableSet.univ _ _))
      (fun _ => ae_of_all _ fun _ => min_le_left _ _) (by simpa using hk)
    filter_upwards [ht,he] with x hx hx'
    rw [hx'] at hx
    have hy' := ENNReal.tendsto_ofReal hx
    rw [ENNReal.ofReal_zero] at hy'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy'
      (fun _ => zero_le _) (fun i => ?_)
    refine (min_le_right _ _).trans ?_
    change localized m 2 univ (hp (v i)) (hb (v i)) x ≤
      ENNReal.ofReal ((scaledChaos (hp (v i)) (hb (v i)) x : Measure B).real univ)
    rw [ofReal_measureReal,localized,Measure.restrict_univ,← lintegral_indicator_one MeasurableSet.univ]
    simp only [indicator_univ]
    exact lintegral_mono fun z => rayWeight_le _ _ _ _
  exact hc.not_ge (ge_of_tendsto hl (hv.tendsto_atTop.eventually h))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpTail -/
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
local instance bCountPalmSharpTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpTail : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hb : ∀ i, β i < 2)

theorem positive_of_one_tail (hβ : Tendsto β atTop (𝓝 2)) {Y : Ω → ℝ}
    (hm : Measurable Y) (hy : CriticalLength.InProbability Pstd (totals hp hb) Y)
    {K : ℝ≥0∞} (hk : K ≠ ∞)
    (ht : ∀ᶠ i in atTop, (∫⁻ x, localized 0 2 univ (hp i) (hb i) x - K ∂Pstd) ≤ 1) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  have hl := fixed_first_moment 0 MeasurableSet.univ hp hb hβ
  rw [measure_univ,mul_one] at hl
  have h₀ : ENNReal.ofReal (1/2) + 1 < ENNReal.ofReal (raySlope 0/2) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have h := first_positive 0
    norm_num at h
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < raySlope 0/2)).mpr (by linarith)
  apply scalar_of_retained hp hb hm hy 0 hk (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [ht,hl.eventually (lt_mem_nhds h₀)] with i hi he
  let F := localized 0 2 univ (hp i) (hb i)
  have hf : Measurable (smallContribution hp hb 0 K i) :=
    measurable_const.min (localized_meas _ _ MeasurableSet.univ _ _)
  have hu : (∫⁻ x, F x ∂Pstd) ≤ (∫⁻ x, smallContribution hp hb 0 K i x ∂Pstd) + 1 := by
    refine le_trans ?_ (add_le_add (le_refl _) hi)
    rw [← lintegral_add_left hf]
    refine lintegral_mono fun x => ?_
    change F x ≤ min K (F x) + (F x - K)
    rcases le_total K (F x) with h|h
    · rw [min_eq_left h,add_tsub_cancel_of_le h]
    rw [min_eq_right h]
    exact le_add_right le_rfl
  exact le_of_not_gt (fun h => he.not_ge
    (hu.trans (add_le_add h.le le_rfl)))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCancel -/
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
local instance bCountPalmCrossCancel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCancel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCancel : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCancel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem cross_density (a b r t : ℝ) (z w : B) (x y : Ω) (hab : 0 ≤ a*b)
    (he : obs (ray t z) x - a/2 * K (ray t z) (ray r w) = obs (ray t z) y) :
    approx b t z x = kernel (√(a*b)) (r*t) (w,z) * approx b t z y := by
  rw [kernel_symm (ray r w) (ray t z), K,ray,ray,chord] at he
  change UniformEmbedding.weight b _ (obs (ray t z) x) = _ * UniformEmbedding.weight b _ (obs (ray t z) y)
  rw [ray,← he,UniformEmbedding.weight,UniformEmbedding.weight,kernel,← Real.exp_add,Real.sq_sqrt hab]
  congr 1
  ring

theorem ray_values {a : ℝ} {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w)) (n : ℕ) (z : B) :
    pathAt z x n - a/2 * K (pt n z) (ray 1 w) = pathAt z y n := by
  have hr : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  have hK : Continuous (fun p => K (ray (radiusAt n) p) (ray 1 w)) := by
    have hne (p : B) : ‖1 - ray (radiusAt n) p * conj (ray 1 w)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro e
      have hh := congrArg norm e
      rw [norm_one,norm_mul,Complex.norm_conj,ray,ray,radial_norm hr.1,
        radial_norm zero_le_one,mul_one] at hh
      exact hr.2.ne hh.symm
    unfold K
    refine continuous_const.mul (Continuous.log ?_ hne)
    unfold ray
    fun_prop
  have hh : obs (ray (radiusAt n) z) x - a/2 * K (ray (radiusAt n) z) (ray 1 w) =
      obs (ray (radiusAt n) z) y := by
    refine congrFun ((denseRange_denseSeq B).equalizer
      ((obs_ray_cont hr hx).sub ((continuous_const (y := a/2)).mul hK)) (obs_ray_cont hr hy) ?_) z
    funext k
    simpa only [Probes.cleared,Probes.seen,allRays,Nat.unpair_pair,Function.comp_apply,
      Pi.sub_apply,Pi.mul_apply,pt,ray] using congrFun (congrArg Prod.snd he) (Nat.pair n k)
  exact hh

variable {a b : ℝ}

theorem cross_shift (hp : 0 < √(a*b)) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w)) (n : ℕ) (z : B) :
    W b (radiusAt n) y z = W b (radiusAt n) x z * (eraseTest hp w (radiusAt n) z : ℝ) := by
  have hr : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  have hh := ray_values hx hy w he n z
  have h := cross_density a b 1 (radiusAt n) z w x y (Real.sqrt_pos.mp hp).le hh
  rw [one_mul] at h
  have hn := norm_sub_norm_le z.val ((radiusAt n:ℂ)*w.val)
  rw [z.property,radial_norm hr.1] at hn
  rw [erase_at hp w z _ ((sub_pos.mpr hr.2).trans_le hn)]
  change approx b (radiusAt n) z x = _ at h
  have heq : W b (radiusAt n) x z = approx b (radiusAt n) z x := by
    simp only [W,radial,if_neg hx,time,approx]
  have heq' : W b (radiusAt n) y z = approx b (radiusAt n) z y := by
    simp only [W,radial,if_neg hy,time,approx]
  rw [heq,heq',h,kernel,mul_comm (Real.exp _ * _),← mul_assoc,← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,one_mul]


end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLimit -/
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
local instance bCountPalmCrossLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (hp : 0 < √(a*b))

theorem cross_cutoff {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w)) (n : ℕ) (hr : radiusAt n ∈ Irad)
    (f : B →ᵇ ℝ≥0) :
    (cutoff b (radiusAt n) hr y).testAgainstNN f =
      (cutoff b (radiusAt n) hr x).testAgainstNN (eraseTest hp w (radiusAt n) * f) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  have hc (y : Ω) : (cutoff b (radiusAt n) hr y : Measure B) =
      mCircle.withDensity (fun z => ENNReal.ofReal (W b (radiusAt n) y z)) := rfl
  simp_rw [hc]
  rw [lintegral_withDensity_eq_lintegral_mul _
      (W_continuous b hr _).measurable.ennreal_ofReal f.continuous.measurable.coe_nnreal_ennreal,
    lintegral_withDensity_eq_lintegral_mul _ (W_continuous b hr _).measurable.ennreal_ofReal
      (eraseTest hp w (radiusAt n) * f).continuous.measurable.coe_nnreal_ennreal]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, Pi.mul_apply,cross_shift hp hx hy w he n,ENNReal.ofReal_mul (W_pos _ _ _ _).le,
    ENNReal.ofReal_coe_nnreal,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,mul_assoc]

theorem cross_limit {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w))
    {k : ℕ → ℕ} (hk : StrictMono k) {μ ν : FiniteMeasure B}
    (hμ : DiskDet.TripleAction.recover b k x μ) (hν : DiskDet.TripleAction.recover b k y ν) :
    (ν : Measure B) = (μ : Measure B).withDensity (fun z => (eraseTest hp w 1 z : ℝ≥0∞)) := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have h₁ := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hν f
  have hmul : Tendsto (fun i => eraseTest hp w (radiusAt (k i)) * f) atTop
      (𝓝 (eraseTest hp w 1 * f)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have hF := ((eraseFactor hp w).curry.continuous.tendsto 1).comp
      (radius_limit.comp hk.tendsto_atTop)
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hF.mul (tendsto_const_nhds (x := f.toContinuousMap)))
  have h₂ := CriticalLength.varying_test hμ hmul
  have h := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (cross_cutoff hp hx hy w he (k i) ⟨r_nonneg _,r_lt _⟩ f).symm))
  rw [← FiniteMeasure.testAgainstNN_coe_eq,h,FiniteMeasure.testAgainstNN_coe_eq,
    lintegral_withDensity_eq_lintegral_mul _ (eraseTest hp w 1).continuous.measurable.coe_nnreal_ennreal
      f.continuous.measurable.coe_nnreal_ennreal]
  exact lintegral_congr fun z => by
    rw [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply]


end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLaw -/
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
local instance bCountPalmCrossLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)

def mixedAt (p : Ω × B) := (allRays.seen p, (sub_limit hc hd p.1 : Measure B))

def mixedWith (q : ℝ) (p : Ω × B) :=
  (addRoot q (allRays.seen p),insertRoot (√(q*b)) p.2 (sub_limit hc hd p.1))

theorem mixedAt_meas : Measurable (mixedAt hc hd) :=
  allRays.seen_meas.prodMk ((sub_limit_meas hc hd).comp measurable_fst)

theorem mixedWith_meas (q : ℝ) : Measurable (mixedWith hc hd q) :=
  ((addRoot_meas q).comp allRays.seen_meas).prodMk
    (insertRoot_meas (√(q*b)) ((sub_measurable_limit hc hd).comp measurable_fst) measurable_snd)

theorem cross_root_law :
    (rootJoint (sub_limit ha hb)).map (mixedAt hc hd) =
      ((Pstd).prod mCircle).map (mixedWith hc hd a) := by
  have ht (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨k,hk,hconv⟩ := sub_converges hc hd radiusAt ht radius_limit id strictMono_id
  let M := sub_limit hc hd
  let good := fun x => x ∉ exceptional ∧ DiskDet.TripleAction.recover b k x (M x) ∧ NoAtoms (M x : Measure B)
  have hg : ∀ᵐ x ∂Pstd, good x := regular_ae.and (hconv.and (sub_atomless hc hd))
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hG (x) (hx : x ∉ N) : good x := by_contra fun h => hx (hN h)
  let A := {p : Ω × B | p.1 ∉ N}
  have hA : MeasurableSet A := measurable_fst hm.compl
  refine joint_image_equal (allRays.cleared_meas a 1) allRays.seen_meas
    (mixedAt_meas hc hd) (mixedWith_meas hc hd a) (allRays.rooted_law ha hb) hA
    (root_fst (sub_measurable_limit ha hb) hm hz)
    ((Measure.quasiMeasurePreserving_fst (ν := mCircle)).ae
      (measure_eq_zero_iff_ae_notMem.mp hz)) ?_
  rintro ⟨x,z⟩ hx ⟨y,w⟩ hy he
  have hw : z = w := congrArg Prod.fst he
  subst z
  obtain ⟨hxr,hxc,hxn⟩ := hG x hx
  obtain ⟨hyr,hyc,_⟩ := hG y hy
  refine Prod.ext ?_ ?_
  · change allRays.seen (x,w) = addRoot a (allRays.seen (y,w))
    rw [← he]
    simp [Probes.seen,Probes.cleared,addRoot]
  · change (M x : Measure B) = insertRoot (√(a*b)) w (M y)
    rw [cross_limit (sqrt_pos.mpr (mul_pos ha hc)) hxr hyr w he hk hxc hyc,insertRoot_cancel (sqrt_pos.mpr (mul_pos ha hc))]

theorem cross_root_formula {F : (B × Ω) × Measure B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, F (mixedAt hc hd (x,w)) ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ w, ∫⁻ x, F (mixedWith hc hd a (x,w)) ∂Pstd ∂mCircle := by
  have h := congrArg (fun μ => ∫⁻ p, F p ∂μ) (cross_root_law ha hb hc hd)
  dsimp only at h
  rw [lintegral_map hf (mixedAt_meas hc hd),lintegral_map hf (mixedWith_meas hc hd a),
    root_joint_int (F := fun p => F (mixedAt hc hd p)) (sub_measurable_limit ha hb)
      (hf.comp (mixedAt_meas hc hd)),
    lintegral_prod_symm (fun p => F (mixedWith hc hd a p)) (hf.comp (mixedWith_meas hc hd a)).aemeasurable] at h
  exact h


end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossWeight -/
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
local instance bCountPalmCrossWeight : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossWeight : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossWeight : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossWeight : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)


def inserted (q : ℝ) (w : B) (y : Ω) := (addRoot q (w,y)).2

theorem inserted_meas (q : ℝ) (w : B) : Measurable (inserted q w) :=
  measurable_snd.comp ((addRoot_meas _).comp measurable_prodMk_left)

include ha hb in
theorem mixed_finite :
    ∀ᵐ w ∂mCircle, ∀ᵐ x ∂Pstd, IsFiniteMeasure
      (insertRoot (√(a*b)) w (sub_limit hc hd x : Measure B)) := by
  have ht : MeasurableSet {p : (B × Ω) × Measure B | p.2 univ ≠ ∞} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_snd)
      (measurableSet_singleton ∞).compl
  have he : ∀ᵐ p ∂((Pstd).prod mCircle).map (mixedWith hc hd a), p.2 univ ≠ ∞ := by
    rw [← cross_root_law ha hb hc hd]
    refine (ae_map_iff (mixedAt_meas hc hd).aemeasurable ht).mpr ?_
    exact ae_of_all _ fun p => measure_ne_top (sub_limit hc hd p.1 : Measure B) univ
  have hh := (ae_map_iff (mixedWith_meas hc hd a).aemeasurable ht).mp he
  have h := (Measure.ae_ae_comm (p := fun x w => (mixedWith hc hd a (x,w)).2 univ ≠ ∞) ((mixedWith_meas hc hd a) ht)).mp (Measure.ae_ae_of_ae_prod hh)
  filter_upwards [h] with w hw
  exact hw.mono fun _ hx => ⟨lt_top_iff_ne_top.mpr hx⟩

theorem cross_once {F : (B × Ω) × B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, F ((w,observe x),z) ∂(sub_limit hc hd x : Measure B)
      ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
    ∫⁻ w, ∫⁻ x, ∫⁻ z, factor (√(a*b)) w z * F ((w,inserted a w (observe x)),z)
      ∂(sub_limit hc hd x : Measure B) ∂Pstd ∂mCircle := by
  let G := fun p : (B × Ω) × Measure B => ∫⁻ z, F (p.1,z) ∂finPart p.2
  have hg : Measurable G := integrate_meas measurable_snd
    (F := fun p => F (p.1.1,p.2)) (hf.comp (by fun_prop))
  refine Eq.trans ?_ ((cross_root_formula ha hb hc hd hg).trans ?_)
  · refine lintegral_congr fun x => lintegral_congr fun w => ?_
    change _ = ∫⁻ z, F ((w,observe x),z) ∂finPart (sub_limit hc hd x : Measure B)
    rw [finPart_eq]
  apply lintegral_congr_ae
  filter_upwards [mixed_finite ha hb hc hd] with w hw
  apply lintegral_congr_ae
  filter_upwards [hw] with x hx
  change (∫⁻ z, F ((w,inserted a w (observe x)),z)
    ∂finPart (insertRoot (√(a*b)) w (sub_limit hc hd x : Measure B))) = _
  rw [finPart_eq]
  exact lintegral_withDensity_eq_lintegral_mul _ (factor_meas _ w)
    (g := fun z => F ((w,inserted a w (observe x)),z)) (hf.comp measurable_prodMk_left)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossPair -/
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
local instance bCountPalmCrossPair : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossPair : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossPair : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossPair : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)


theorem root_observation {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ z, F (z,observe x) ∂(sub_limit hc hd x : Measure B) ∂Pstd) =
      ∫⁻ z, ∫⁻ x, F (z,inserted b z (observe x)) ∂Pstd ∂mCircle :=
  single_root_formula hc hd (F := fun p => F p.1) (hf.comp measurable_fst)

theorem cross_pair {F : (B × Ω) × B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ w, ∫⁻ z, F ((w,observe x),z) ∂(sub_limit hc hd x : Measure B)
      ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
    ∫⁻ w, ∫⁻ z, factor (√(a*b)) w z *
      ∫⁻ x, F ((w,inserted a w (inserted b z (observe x))),z) ∂Pstd ∂mCircle ∂mCircle := by
  rw [cross_once ha hb hc hd hf]
  refine lintegral_congr fun w => ?_
  let G := fun p : B × Ω => factor (√(a*b)) w p.1 * F ((w,inserted a w p.2),p.1)
  have hg : Measurable G := ((factor_meas _ w).comp measurable_fst).mul
    (hf.comp ((measurable_const.prodMk ((inserted_meas _ _).comp measurable_snd)).prodMk measurable_fst))
  refine (root_observation hc hd hg).trans (lintegral_congr fun z => ?_)
  dsimp only [G]
  rw [lintegral_const_mul' _ _ (factor_finite _ _ _)]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDecode -/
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
local instance bCountPalmCrossDecode : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDecode : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDecode : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDecode : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem approximate_exists (n : ℕ) (z : B) :
    ∃ k, dist z (denseSeq B k) < 1/((n:ℝ)+1) :=
  (denseRange_denseSeq B).exists_dist_lt z (by positivity)

def approach (n : ℕ) (z : B) := Nat.find (approximate_exists n z)

theorem approach_meas (n : ℕ) : Measurable (approach n) :=
  measurable_find (approximate_exists n) (fun _ =>
    measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem approach_limit (z : B) :
    Tendsto (fun n => denseSeq B (approach n z)) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm]
  exact (Nat.find_spec (approximate_exists n z)).trans hn

def readPath (y : Ω) (z : B) (i : ℕ) :=
  limUnder atTop (fun n => y (Nat.pair i (approach n z)))

theorem readPath_meas : Measurable (fun p : Ω × B => readPath p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  have hm : Measurable (fun p : Ω × ℕ => p.1 (Nat.pair i p.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair i k)
  exact (hm.comp (measurable_fst.prodMk ((approach_meas n).comp measurable_snd))).stronglyMeasurable

theorem readPath_eq (y : Ω) (z : B) (i : ℕ) {f : B → ℝ} (hf : Continuous f)
    (h : ∀ k, y (Nat.pair i k) = f (denseSeq B k)) : readPath y z i = f z := by
  unfold readPath
  simp_rw [h]
  exact ((hf.tendsto z).comp (approach_limit z)).limUnder_eq

theorem readPath_sample {x : Ω} (hx : x ∉ exceptional) (z : B) :
    readPath (observe x) z = pathAt z x := by
  funext i
  apply readPath_eq _ _ _ (DiskDet.TripleAction.rays.cont_obs hx i)
  intro k
  simp only [observe,rays,allRays,DiskDet.TripleAction.rays,Nat.unpair_pair]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
