import DiskDet.PalmNearRoot

/-! ## PalmNearMass -/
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
local instance bCountPalmNearMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearMass : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearMass : Nonempty B := ⟨unitMark⟩
local instance probPalmNearMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def sizeOfChaos (C : Ω → FiniteMeasure B) (x : Ω) := (C x : Measure B) Set.univ

theorem size_meas {C : Ω → FiniteMeasure B} (hc : Measurable C) :
    Measurable (sizeOfChaos C) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp hc)

theorem size_root_estimate (C : Ω → FiniteMeasure B) {a : ℝ} (ha : 0 < a) (hb : a ≤ 2)
    {n : ℕ} (hn : 100 ≤ n) (ht : (slack n+1)*(2-a)^2*n ≤ 4) (m : ℕ)
    {r : ℝ} (hr : radiusAt n ≤ r) (hr' : r ≤ 1)
    (he : ∀ F : B × Ω → ℝ≥0∞, Measurable F →
      (∫⁻ x, ∫⁻ z, F (netProbes.cleared a r (x,z)) ∂(C x : Measure B) ∂Pstd) =
      ∫⁻ z, ∫⁻ x, F (netProbes.seen (x,z)) ∂Pstd ∂mCircle) :
    (∫⁻ x in goodGrid m, sizeOfChaos C x ∂Pstd) ≤ smallMassRate m n := by
  have h := passNet_estimate (sub_nonneg.mpr hb) (by linarith) hn ht m
  rw [← he _ (measurable_one.indicator (passNet_meas _ _ _))] at h
  rw [← lintegral_indicator (goodGrid_meas m)]
  refine (lintegral_mono ?_).trans h
  intro x
  by_cases hx : x ∈ goodGrid m
  · rw [indicator_of_mem hx]
    have hh (z : B) : (passNet (2-a) n m).indicator (1 : B × Ω → ℝ≥0∞)
        (netProbes.cleared a r (x,z)) = 1 :=
      indicator_of_mem (passNet_clear ha hb hr hr' hx z) _
    simp only [hh,lintegral_const,one_mul,sizeOfChaos,le_refl]
  · rw [indicator_of_notMem hx]
    exact zero_le _

theorem sub_size_estimate {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {n : ℕ} (hn : 100 ≤ n) (ht : (slack n+1)*(2-a)^2*n ≤ 4) (m : ℕ) :
    (∫⁻ x in goodGrid m, sizeOfChaos (sub_limit ha hb) x ∂Pstd) ≤ smallMassRate m n :=
  size_root_estimate _ ha hb.le hn ht m (r_lt n).le le_rfl
    (fun _ hf => netProbes.rooted_integral ha hb hf)

theorem cutoff_size_estimate {a : ℝ} (ha : 0 < a) (hb : a ≤ 2) {r : ℝ} (hr : r ∈ Irad)
    {n : ℕ} (hn : 100 ≤ n) (ht : (slack n+1)*(2-a)^2*n ≤ 4) (hl : radiusAt n ≤ r) (m : ℕ) :
    (∫⁻ x in goodGrid m, sizeOfChaos (cutoff a r hr) x ∂Pstd) ≤ smallMassRate m n := by
  apply size_root_estimate _ ha hb hn ht m hl hr.2.le
  intro F hf
  rw [netProbes.rooted_cutoff a hr hf,
    lintegral_prod_symm (fun p => F (netProbes.seen p)) (hf.comp netProbes.seen_meas).aemeasurable]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearZero -/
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
local instance bCountPalmNearZero : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearZero : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearZero : Nonempty B := ⟨unitMark⟩
local instance probPalmNearZero : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem envelope_zero (m : ℕ) : Tendsto (envelope m) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(-5/12:ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/12)).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (ht.const_mul (constantRate m))

theorem smallMassRate_zero (m : ℕ) : Tendsto (smallMassRate m) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => survivalRate n (ceilingAt (m+4) n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (envelope_zero (m+4))
      (Eventually.of_forall fun _ => zero_le _)
    filter_upwards [eventually_gt_atTop 0,slack_eventually] with n hn hh
    exact survival_envelope (m+4) hn hh (by linarith [ceiling_nonneg (m+4) n])
      (ceiling_nonneg _ _)
  have he : Tendsto totalRate atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top error_summable
  have hl : Tendsto (lowRate m) atTop (𝓝 0) := by
    simpa only [add_zero] using hs.add (he.add he)
  have ht := ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp 2)))
  have hr := ENNReal.tendsto_atTop_zero_of_tsum_ne_top slack_sum.tsum_ofReal_ne_top
  simpa only [mul_zero,add_zero] using ht.add hr

theorem grid_mono {m k : ℕ} (h : m ≤ k) : goodGrid m ⊆ goodGrid k :=
  fun _ hx j i => (hx j i).trans (add_le_add_left (Nat.cast_le.mpr h) _)

theorem grid_subsequence {C : ℕ → Ω → FiniteMeasure B}
    (hl : ∀ m, Tendsto (fun i => ∫⁻ x in goodGrid m, sizeOfChaos (C i) x ∂Pstd) atTop (𝓝 0)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      (∑' m, ∫⁻ x in goodGrid m, sizeOfChaos (C (v m)) x ∂Pstd) ≠ ∞ := by
  have h (m : ℕ) := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.mp (hl m))
    (ENNReal.ofReal (Real.exp (-slack m))) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  choose N hN using h
  let v := Nat.rec (motive := fun _ => ℕ) (N 0) (fun i k => max (N (i+1)) (k+1))
  have hv : StrictMono v := strictMono_nat_of_lt_succ (fun i =>
    (Nat.lt_succ_self (v i)).trans_le (le_max_right _ _))
  have hn (i : ℕ) : N i ≤ v i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact le_max_left _ _
  exact ⟨v,hv,ne_top_of_le_ne_top slack_sum.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun i => hN i _ (hn i))⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearVanish -/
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
local instance bCountPalmNearVanish : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearVanish : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearVanish : Nonempty B := ⟨unitMark⟩
local instance probPalmNearVanish : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem vanish_of_grid {C : ℕ → Ω → FiniteMeasure B} (hc : ∀ i, Measurable (C i))
    (hl : ∀ m, Tendsto (fun i => ∫⁻ x in goodGrid m, sizeOfChaos (C i) x ∂Pstd) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd C (fun _ => 0) := by
  intro u hu
  obtain ⟨v,hv,he⟩ := grid_subsequence (C := C ∘ u)
    (fun m => (hl m).comp hu.tendsto_atTop)
  let f := fun i => (goodGrid i).indicator (sizeOfChaos (C (u (v i))))
  have hf (i) : Measurable (f i) := (size_meas (hc _)).indicator (goodGrid_meas _)
  have ht : (∫⁻ x, ∑' i, f i x ∂Pstd) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aemeasurable)]
    simp only [f,lintegral_indicator (goodGrid_meas _)]
    exact he
  refine ⟨v,hv,?_⟩
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hf) ht,goodGrid_ae] with x hx hg
  obtain ⟨m,hm⟩ := hg
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  apply ENNReal.tendsto_coe.mp
  rw [ENNReal.coe_zero]
  refine (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne).congr' ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  simp only [f,indicator_of_mem (grid_mono hi hm),FiniteMeasure.ennreal_mass,sizeOfChaos]

theorem vanish_of_cost {C : ℕ → Ω → FiniteMeasure B} (hc : ∀ i, Measurable (C i))
    (hl : ∀ m, ∀ n : ℕ, 100 ≤ n → ∀ᶠ i in atTop,
      (∫⁻ x in goodGrid m, sizeOfChaos (C i) x ∂Pstd) ≤ smallMassRate m n) :
    CriticalLength.InProbability Pstd C (fun _ => 0) := by
  apply vanish_of_grid hc
  intro m
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 100).and
    (ENNReal.tendsto_nhds_zero.mp (smallMassRate_zero m) ε hε)).exists
  exact (hl m n hn).mono fun _ hi => hi.trans he

theorem gap_small {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 2)) (n : ℕ) :
    ∀ᶠ i in atTop, (slack n+1)*(2-a i)^2*n ≤ 4 := by
  have ht := ((((tendsto_const_nhds (x := (2:ℝ))).sub h).pow 2).const_mul
    (slack n+1)).mul_const (n:ℝ)
  exact ht.eventually (ge_mem_nhds (by norm_num))

theorem sub_vanish {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (h : Tendsto a atTop (𝓝 2)) :
    CriticalLength.InProbability Pstd (fun i => sub_limit (ha i) (hb i)) (fun _ => 0) := by
  apply vanish_of_cost (fun i => sub_measurable_limit _ _)
  intro m n hn
  exact (gap_small h n).mono fun i ht => sub_size_estimate (ha i) (hb i) hn ht m

theorem radial_vanish {a r : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ 2)
    (hr : ∀ i, r i ∈ Irad) (h : Tendsto a atTop (𝓝 2)) (hl : Tendsto r atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd (fun i => cutoff (a i) (r i) (hr i)) (fun _ => 0) := by
  apply vanish_of_cost (fun i => measurable_cutoff _ _)
  intro m n hn
  filter_upwards [gap_small h n,hl.eventually (le_mem_nhds (r_lt n))] with i ht hi
  exact cutoff_size_estimate (ha i) (hb i) (hr i) hn ht hi m

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearRate -/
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
local instance bCountPalmNearRate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearRate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearRate : Nonempty B := ⟨unitMark⟩
local instance probPalmNearRate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def gridConstant (m : ℕ) : ℝ := exp 2 * (18 + 2*m + 16 + 6*exp 13) + 1

theorem low_rate_explicit (m : ℕ) {n : ℕ} (hn : 0 < n) :
    lowRate m n ≤ ENNReal.ofReal ((18 * slack n + 2*m + 16 + 6*exp 13) / √(n:ℝ)) := by
  have he := totalRate_bound hn
  have hh := ceiling_nonneg (m+4) n
  have ht := tolerance_nonneg n
  unfold lowRate survivalRate smallRate
  refine (add_le_add (add_le_add (le_refl _) he) (add_le_add he he)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  unfold ceilingAt tolerance
  push_cast
  ring

theorem tail_explicit {n : ℕ} (hn : 0 < n) :
    exp (-slack n) ≤ 1 / √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [slack,two_mul,exp_add,exp_log (by positivity)]
  nlinarith [sq_sqrt hp.le,sq_nonneg (√(n:ℝ) - 1)]

theorem small_rate_explicit (m : ℕ) {n : ℕ} (hn : 0 < n) :
    smallMassRate m n ≤ ENNReal.ofReal (gridConstant m * ((1+slack n) / √(n:ℝ))) := by
  have h := slack_nonneg n
  refine (add_le_add (mul_le_mul_of_nonneg_left (low_rate_explicit m hn)
    (zero_le (ENNReal.ofReal (exp 2)))) (ENNReal.ofReal_le_ofReal (tail_explicit hn))).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← mul_div_assoc,← add_div,← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold gridConstant
  have h₁ : 0 ≤ exp 2 * ((2*m + 16 + 6*exp 13) * slack n) := by positivity
  linarith [exp_pos 2]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearSpeed -/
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
local instance bCountPalmNearSpeed : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearSpeed : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearSpeed : Nonempty B := ⟨unitMark⟩
local instance probPalmNearSpeed : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem scaled_grid_zero {C : ℕ → Ω → FiniteMeasure B} (hc : ∀ i, Measurable (C i))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {d : ℕ → ℝ≥0} (hd : Tendsto (fun i => (d i:ℝ) * ((1+slack (k i)) / √(k i:ℝ))) atTop (𝓝 0))
    (hs : ∀ m, ∀ᶠ i in atTop,
      (∫⁻ x in goodGrid m, sizeOfChaos (C i) x ∂Pstd) ≤ smallMassRate m (k i)) :
    CriticalLength.InProbability Pstd (fun i x => d i • C i x) (fun _ => 0) := by
  apply vanish_of_grid
  · intro i
    suffices Measurable (fun x => ((d i • C i x : FiniteMeasure B) : Measure B)) from this.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s h
    have hu := (Measure.measurable_coe h).comp (measurable_subtype_coe.comp (hc i))
    exact (measurable_const (a := (d i:ℝ≥0∞))).mul hu
  intro m
  have ht := ENNReal.tendsto_ofReal (hd.const_mul (gridConstant m))
  rw [mul_zero,ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hs m,hk.eventually (eventually_gt_atTop 0)] with i hi hk'
  change (∫⁻ x in goodGrid m, (d i:ℝ≥0∞) * sizeOfChaos (C i) x ∂Pstd) ≤ _
  rw [lintegral_const_mul _ (size_meas (hc i))]
  refine (mul_le_mul_of_nonneg_left (hi.trans (small_rate_explicit m hk')) (zero_le _)).trans ?_
  rw [mul_left_comm (gridConstant m),ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

theorem sub_scaled_zero {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hg : ∀ᶠ i in atTop, (slack (k i)+1)*(2-a i)^2*k i ≤ 4)
    {d : ℕ → ℝ≥0} (hd : Tendsto (fun i => (d i:ℝ) * ((1+slack (k i)) / √(k i:ℝ))) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd (fun i x => d i • sub_limit (ha i) (hb i) x) (fun _ => 0) := by
  apply scaled_grid_zero (fun i => sub_measurable_limit (ha i) (hb i)) hk hd
  intro m
  filter_upwards [hg,hk.eventually (eventually_ge_atTop 100)] with i hi ht
  exact sub_size_estimate _ _ ht hi m

theorem critical_radial_scaled_zero {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Irad)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hl : ∀ᶠ i in atTop, radiusAt (k i) ≤ r i)
    {d : ℕ → ℝ≥0} (hd : Tendsto (fun i => (d i:ℝ) * ((1+slack (k i)) / √(k i:ℝ))) atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd (fun i x => d i • cutoff 2 (r i) (hr i) x) (fun _ => 0) := by
  apply scaled_grid_zero (fun i => measurable_cutoff 2 (hr i)) hk hd
  intro m
  filter_upwards [hl,hk.eventually (eventually_ge_atTop 100)] with i hi ht
  exact cutoff_size_estimate two_pos le_rfl (hr i) ht (by norm_num) hi m

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearWindow -/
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
local instance bCountPalmNearWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmNearWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def windowSize (δ : ℝ) := 1 + 2 * log (2+4/δ^2)

theorem last_scale {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, (slack k+1)*δ^2*k ≤ 4 ∧ 4 < (slack (k+1)+1)*δ^2*(k+1:ℕ) := by
  classical
  have h : ∃ j : ℕ, 4 < (slack j+1)*δ^2*j := by
    obtain ⟨j,hj⟩ := exists_nat_gt (4/δ^2)
    rw [div_lt_iff₀ (by positivity : 0 < δ^2)] at hj
    refine ⟨j,hj.trans_le ?_⟩
    nlinarith [mul_nonneg (slack_nonneg j) (show 0 ≤ δ^2*j by positivity)]
  have hu := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at hu; norm_num at hu
  | succ k =>
    rw [e] at hu
    exact ⟨k,le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)),hu⟩

theorem window_comparison {δ : ℝ} (hd : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    (hl : (slack k+1)*δ^2*k ≤ 4) (hu : 4 < (slack (k+1)+1)*δ^2*(k+1:ℕ)) :
    (1+slack k)/√(k:ℝ) ≤ δ * windowSize δ * √(windowSize δ) := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have he : (k:ℝ) ≤ 4 / δ^2 := by
    rw [le_div_iff₀ (by positivity : 0 < δ^2)]
    nlinarith [mul_nonneg (slack_nonneg k) (show 0 ≤ δ^2*k by positivity)]
  have ht : slack (k+1)+1 ≤ windowSize δ := by
    unfold slack windowSize
    push_cast
    linarith [log_le_log (by positivity : 0 < (k:ℝ)+1+1)
      (show (k:ℝ)+1+1 ≤ 2+4/δ^2 by linarith)]
  have hw : 0 < windowSize δ := by linarith [slack_nonneg (k+1)]
  have hb : 1 ≤ δ * √(windowSize δ) * √(k:ℝ) := by
    have hx : 4 ≤ windowSize δ * δ^2 * (2*k) := by
      push_cast at hu
      apply hu.le.trans
      have := slack_nonneg (k+1)
      gcongr
      linarith
    have hy : 1 ≤ (δ * √(windowSize δ) * √(k:ℝ))^2 := by
      rw [mul_pow,mul_pow,sq_sqrt hw.le,sq_sqrt (by positivity)]
      nlinarith
    nlinarith [show 0 ≤ δ * √(windowSize δ) * √(k:ℝ) by positivity]
  rw [div_le_iff₀ (by positivity : 0 < √(k:ℝ))]
  calc
    _ ≤ windowSize δ := by linarith [slack_mono (Nat.le_succ k)]
    _ ≤ windowSize δ * (δ * √(windowSize δ) * √(k:ℝ)) := le_mul_of_one_le_right hw.le hb
    _ = _ := by ring

theorem near_subscale {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (h : Tendsto a atTop (𝓝 2)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun i => (d i:ℝ) * ((2-a i) * windowSize (2-a i) * √(windowSize (2-a i))))
      atTop (𝓝 0)) :
    CriticalLength.InProbability Pstd (fun i x => d i • sub_limit (ha i) (hb i) x) (fun _ => 0) := by
  choose k hl hu using fun i => last_scale (sub_pos.mpr (hb i))
  have hk : Tendsto k atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro j
    filter_upwards [gap_small h j] with i hi
    by_contra! he
    have hh : k i + 1 ≤ j := he
    apply (hu i).not_ge
    apply le_trans _ hi
    have := slack_nonneg (k i + 1)
    have hs := slack_nonneg j
    gcongr
    exact slack_mono hh
  apply sub_scaled_zero ha hb hk (Eventually.of_forall hl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
  · filter_upwards with i
    have := slack_nonneg (k i)
    positivity
  · filter_upwards [hk.eventually (eventually_ge_atTop 1)] with i hi
    exact mul_le_mul_of_nonneg_left
      (window_comparison (sub_pos.mpr (hb i)) hi (hl i) (hu i)) (NNReal.coe_nonneg _)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpGate -/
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
local instance bCountPalmSharpGate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpGate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpGate : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpGate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def fence (m i : ℕ) : ℝ := slack i + m + 4

def gate (m i : ℕ) (z : ℝ) := max 0 (fence m i + 1 - z)

def alive (m : ℕ) (y : Ω) : ℕ → ℝ
  | 0 => 1
  | n+1 => min (alive m y n) (gate m n (y n))

def loss (m n : ℕ) (y : Ω) := alive m y n - alive m y (n+1)

theorem alive_meas (m n : ℕ) : Measurable fun y => alive m y n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [alive,gate]
    exact ih.min (measurable_const.max (measurable_const.sub (measurable_pi_apply n)))

theorem loss_meas (m n : ℕ) : Measurable (loss m n) :=
  (alive_meas m n).sub (alive_meas m _)

theorem alive_pos (m : ℕ) (y : Ω) (n : ℕ) : 0 ≤ alive m y n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact le_min ih (le_max_left _ _)

theorem alive_anti (m : ℕ) (y : Ω) : Antitone (alive m y) :=
  antitone_nat_of_succ_le (fun _ => min_le_left _ _)

theorem alive_le (m : ℕ) (y : Ω) (n : ℕ) : alive m y n ≤ 1 := alive_anti m y (Nat.zero_le _)

theorem loss_pos (m n : ℕ) (y : Ω) : 0 ≤ loss m n y :=
  sub_nonneg.mpr (alive_anti m y (Nat.le_succ _))

theorem alive_below {m n : ℕ} {y : Ω} (h : 0 < alive m y n) {i : ℕ} (hi : i < n) :
    y i < fence m i + 1 := by
  have ht : 0 < gate m i (y i) :=
    h.trans_le ((alive_anti m y hi).trans (min_le_right _ _))
  exact sub_pos.mp ((lt_max_iff.mp ht).resolve_left (lt_irrefl _))

theorem alive_full {m n : ℕ} {y : Ω} (hy : ∀ i < n, y i ≤ fence m i) : alive m y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alive,ih (fun i hi => hy i (by omega))]
    exact min_eq_left (le_max_of_le_right (by linarith [hy n (by omega)]))

theorem loss_start {m n : ℕ} {y : Ω} (h : 0 < loss m n y) :
    0 < alive m y n ∧ fence m n < y n := by
  have ht := sub_pos.mp h
  refine ⟨(alive_pos _ _ _).trans_lt ht,?_⟩
  rw [alive, min_lt_iff] at ht
  have he := (le_max_right _ _).trans_lt ((ht.resolve_left (lt_irrefl _)).trans_le (alive_le m y n))
  linarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpCov -/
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
local instance bCountPalmSharpCov : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpCov : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpCov : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpCov : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem near_diag (u : B) (i : ℕ) : K (nearProbe u i) (nearProbe u i) = 2*i := pt_diag _ _

theorem pair_grid (u : B) {i j : ℕ} (h : i ≤ j) :
    |K (nearProbe u i) (nearProbe u j) / 2 - i| ≤ 5 := by
  let v := gridPt i (gridIndex i u)
  let w := gridPt j (gridIndex j u)
  let r := radiusAt i * radiusAt j
  let y := (r:ℂ) * v.val
  have hr : 0 ≤ r := mul_nonneg (r_nonneg _) (r_nonneg _)
  have hs : r ≤ radiusAt i := mul_le_of_le_one_right (r_nonneg _) (r_lt _).le
  have hc : 1-r ≤ exp (-(i:ℝ)) := by
    rw [← r_time,sq]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (r_mono h) (r_nonneg _)) _
  have ht : exp (-(i:ℝ)) / 2 ≤ 1-r := by
    rw [← r_time]
    nlinarith [sq_nonneg (1-radiusAt i)]
  have hp : exp (-(i:ℝ)) / 2 ≤ ‖w.val-y‖ := by
    have hh := norm_sub_norm_le w.val y
    rw [w.property,show ‖y‖ = r from radial_norm hr v] at hh
    exact ht.trans hh
  have hu : ‖w.val-y‖ ≤ 5 * exp (-(i:ℝ)) := by
    have hh := norm_sub_le_norm_sub_add_norm_sub w.val v.val y
    have hd : ‖v.val-y‖ = 1-r := by
      unfold y
      rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
        v.property,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (hs.trans_lt (r_lt _)))]
    have hb := norm_sub_le_norm_sub_add_norm_sub w.val u.val v.val
    rw [norm_sub_rev u.val] at hb
    have hj : exp (-(j:ℝ)) ≤ exp (-(i:ℝ)) := by gcongr
    have ha : ‖v.val-u.val‖ ≤ 2 * exp (-(i:ℝ)) := grid_near _ _
    have hw : ‖w.val-u.val‖ ≤ 2 * exp (-(j:ℝ)) := grid_near _ _
    linarith
  have h₁ := log_le_log (by positivity) hp
  have h₂ := log_le_log (lt_of_lt_of_le (by positivity) hp) hu
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h₁
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h₂
  rw [K,nearProbe,nearProbe,gridRead,gridRead,pt,pt,chord]
  change |-2 * log ‖w.val-y‖ / 2 - i| ≤ 5
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

def perturb (u : B) (j : ℕ) (d : ℝ) (y : Ω) (i : ℕ) :=
  y i + d/2 * K (nearProbe u i) (nearProbe u j) - d*i

theorem perturb_end (u : B) (j : ℕ) (d : ℝ) (y : Ω) : perturb u j d y j = y j := by
  rw [perturb,near_diag]; ring

theorem perturb_bound (u : B) {i j : ℕ} (hi : i ≤ j) (d : ℝ) (y : Ω) :
    |perturb u j d y i - y i| ≤ |d| * 5 := by
  unfold perturb
  rw [show ∀ z : ℝ, y i + d / 2 * z - d*i - y i = d*(z/2-i) by intro z; ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (pair_grid u hi) (abs_nonneg _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpCompare -/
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
local instance bCountPalmSharpCompare : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpCompare : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpCompare : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpCompare : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem alive_compare {y z : Ω} {d : ℝ} (hd : 0 ≤ d) (m n : ℕ)
    (h : ∀ i < n, z i ≤ y i + d) :
    alive m y n ≤ alive m z n + d := by
  induction n with
  | zero => simp [alive,hd]
  | succ n ih =>
    rw [alive,alive, ← min_add_add_right]
    refine le_min ((min_le_left _ _).trans (ih (fun i hi => h i (by omega))))
      ((min_le_right _ _).trans ?_)
    unfold gate
    exact max_le (by linarith [le_max_left (0:ℝ) (fence m n + 1 - z n)])
      (by linarith [h n (by omega),le_max_right (0:ℝ) (fence m n + 1 - z n)])

theorem loss_compare {y z : Ω} {d : ℝ} (hd : 0 ≤ d) (m n : ℕ)
    (h : ∀ i < n, z i ≤ y i + d) (he : z n = y n) :
    loss m n y ≤ loss m n z + d := by
  have ha := alive_compare hd m n h
  simp only [loss,alive,he]
  have h₁ := min_le_left (alive m z n) (gate m n (y n))
  have h₂ := min_le_right (alive m z n) (gate m n (y n))
  rcases le_total (alive m y n) (gate m n (y n)) with h'|h'
  · rw [min_eq_left h']; linarith
  · rw [min_eq_right h']; linarith

def atWall (m n : ℕ) : Set Ω :=
  {y | fence m n < y n ∧ ∀ i < n, y i ≤ fence m i + 6}

theorem wall_meas (m n : ℕ) : MeasurableSet (atWall m n) := by
  simp only [atWall,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i) measurable_const)

theorem perturb_loss (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (y : Ω) :
    loss m n (perturb u n (-d) y) ≤ loss m n (perturb u n d y) + 10*d := by
  apply loss_compare (by positivity) _ _ _ (by rw [perturb_end,perturb_end])
  intro i hi
  have h₁ := perturb_bound u hi.le d y
  have h₂ := perturb_bound u hi.le (-d) y
  rw [abs_of_nonneg hd] at h₁
  rw [abs_neg,abs_of_nonneg hd] at h₂
  linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

theorem loss_wall (u : B) {m n : ℕ} {d : ℝ} (hd : |d| ≤ 1) {y : Ω}
    (h : 0 < loss m n (perturb u n d y)) : y ∈ atWall m n := by
  obtain ⟨ht,he⟩ := loss_start h
  rw [perturb_end] at he
  refine ⟨he,fun i hi => ?_⟩
  linarith [alive_below ht hi,(abs_le.mp (perturb_bound u hi.le d y)).1]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpDensity -/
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
local instance bCountPalmSharpDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDensity : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem tilt_gap {d y v s t : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hst : s ≤ t + 10*d) :
    exp (d/2*y - (d/2)^2*v/2)*s ≤ exp (-d/2*y - (-d/2)^2*v/2)*t +
      (128*d)*exp (y/64) := by
  let a := d/2*y - (d/2)^2*v/2
  have he : -d/2*y - (-d/2)^2*v/2 = -d*y+a := by unfold a; ring
  have h₁ : s ≤ exp (-d*y) * t + d*(y+10) := by
    have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (-d*y)) hs
    have hh := mul_le_mul_of_nonneg_left hst (exp_pos (-d*y)).le
    have hb := mul_le_mul_of_nonneg_right
      (exp_le_one_iff.mpr (show -d*y ≤ 0 by nlinarith)) hd
    linarith [mul_le_mul_of_nonneg_left hs' (mul_nonneg hd hy)]
  have h₂ : exp a * (y+10) ≤ 128 * exp (y/64) := by
    have hh : a ≤ y/128 := by
      unfold a
      linarith [mul_nonneg (sq_nonneg (d/2)) hv,mul_le_mul_of_nonneg_right hd' hy]
    have hb : y+10 ≤ 128 * exp (y/128) := by linarith [add_one_le_exp (y/128)]
    calc
      _ ≤ exp (y/128) * (128 * exp (y/128)) := by gcongr
      _ = _ := by rw [mul_left_comm,← exp_add]; ring_nf
  rw [he,exp_add]
  change exp a * s ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos a).le,mul_le_mul_of_nonneg_left h₂ hd]

def paid (m n : ℕ) (y : Ω) := ENNReal.ofReal (loss m n y)
def wallCost (m n : ℕ) := (atWall m n).indicator (fun y => ENNReal.ofReal (exp (y n / 64)))

theorem signed_compare (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64) (y : Ω) :
    HalfPlane.tilt (d/2) (2*n) (y n) * paid m n (perturb u n (-d) y) ≤
    HalfPlane.tilt (-d/2) (2*n) (y n) * paid m n (perturb u n d y) +
      ENNReal.ofReal (128*d) * wallCost m n y := by
  by_cases h : 0 < loss m n (perturb u n (-d) y)
  · have hw := loss_wall u (show |-d| ≤ 1 by rw [abs_neg,abs_of_nonneg hd]; linarith) h
    have hy : 0 ≤ y n := by
      have he := hw.1
      unfold fence at he
      linarith [slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
    have hl : loss m n (perturb u n (-d) y) ≤ 1 :=
      (sub_le_self _ (alive_pos _ _ _)).trans (alive_le _ _ _)
    unfold HalfPlane.tilt paid wallCost
    rw [indicator_of_mem hw,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (loss_pos _ _ _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (tilt_gap hd hd' hy (by positivity) h.le hl (perturb_loss u m n hd y))
  · rw [paid,ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]
    exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpShift -/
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
local instance bCountPalmSharpShift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpShift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpShift : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpShift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def drift (d : ℝ) (y : Ω) (i : ℕ) := y i + d*i

theorem drift_obs (u : B) (m n : ℕ) (d : ℝ) :
    (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd) =
    ∫⁻ x, HalfPlane.tilt (d/2) (2*n) (readAt u x n) *
      paid m n (perturb u n (-d) (readAt u x)) ∂Pstd := by
  let F := fun y => paid m n (perturb u n (-d) y)
  have hm : Measurable F := (loss_meas m n).ennreal_ofReal.comp
    (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).add_const _).sub_const _)
  have he := tilt_test (nearProbe u) (nearProbe_lt u) (nearProbe_lt u n) d hm
  rw [← near_diag u n]
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro x
  unfold F
  apply congrArg (paid m n)
  funext i
  unfold drift readAt perturb
  ring

def expense (u : B) (m n : ℕ) := ∫⁻ x, wallCost m n (readAt u x) ∂Pstd

theorem loss_inequality (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64) :
    (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd) ≤
    (∫⁻ x, paid m n (drift (-d) (readAt u x)) ∂Pstd) +
      ENNReal.ofReal (128*d) * expense u m n := by
  rw [drift_obs, drift_obs u m n (-d),neg_neg,expense,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h₀ : Measurable (fun y : Ω => exp (y n / 64)) := by fun_prop
  have h : Measurable (fun x => ENNReal.ofReal (128*d) * wallCost m n (readAt u x)) :=
    measurable_const.mul ((h₀.ennreal_ofReal.indicator
      (wall_meas m n)).comp (readAt_meas u))
  rw [← lintegral_add_right _ h]
  exact lintegral_mono (fun x => signed_compare u m n hd hd' _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpBalance -/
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
local instance bCountPalmSharpBalance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpBalance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpBalance : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpBalance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def residue (u : B) (m : ℕ) (d : ℝ) (n : ℕ) :=
  ∫⁻ x, ENNReal.ofReal (alive m (drift d (readAt u x)) n) ∂Pstd

theorem residue_le (u : B) (m : ℕ) (d : ℝ) (n : ℕ) : residue u m d n ≤ 1 := by
  refine le_trans (b := ∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd) (lintegral_mono ?_) (by simp)
  exact fun _ => ENNReal.ofReal_le_one.mpr (alive_le _ _ _)

theorem residue_split (u : B) (m : ℕ) (d : ℝ) (n : ℕ) :
    residue u m d n = residue u m d (n+1) + ∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd := by
  have hm : Measurable (fun x => drift d (readAt u x)) :=
    measurable_pi_lambda _ fun i => (obs_meas _).add_const _
  have hh : Measurable (fun x => paid m n (drift d (readAt u x))) := (loss_meas m n).ennreal_ofReal.comp hm
  unfold residue
  rw [← lintegral_add_right _ hh]
  apply lintegral_congr
  intro x
  rw [paid,← ENNReal.ofReal_add (alive_pos _ _ _) (loss_pos _ _ _),loss,add_sub_cancel]

theorem compare_residue (u : B) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64)
    (n : ℕ) :
    residue u m (-d) n ≤ residue u m d n +
      ENNReal.ofReal (128*d) * ∑ i ∈ Finset.range n, expense u m i := by
  induction n with
  | zero => simp [residue,alive]
  | succ n ih =>
    let A := ∫⁻ x, paid m n (drift (-d) (readAt u x)) ∂Pstd
    have ha : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_left (le_refl A)).trans ((residue_split u m (-d) n).symm.le.trans (residue_le _ _ _ _)))
    rw [residue_split u m (-d) n,residue_split u m d n] at ih
    rw [Finset.sum_range_succ,mul_add]
    apply (ENNReal.add_le_add_iff_left ha).mp
    rw [add_comm A]
    refine ih.trans ?_
    refine le_trans (add_le_add (add_le_add le_rfl (loss_inequality u m n hd hd')) le_rfl) ?_
    dsimp [A]
    exact le_of_eq (by simp only [add_assoc,add_comm,add_left_comm])

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
