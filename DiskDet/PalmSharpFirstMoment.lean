import DiskDet.PalmSharpFinite
import Mathlib.Analysis.Normed.Group.Tannery
import DiskDet.CircleProcessLaw

/-! ## PalmSharpRemain -/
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
local instance bCountPalmSharpRemain : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRemain : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRemain : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRemain : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def permanent (m : ℕ) (y : Ω) := ⨅ n, ENNReal.ofReal (alive m y n)

theorem permanent_meas (m : ℕ) : Measurable (permanent m) :=
  Measurable.iInf fun n => (alive_meas m n).ennreal_ofReal

theorem permanent_le (m : ℕ) (y : Ω) : permanent m y ≤ 1 :=
  (iInf_le _ 0).trans (ENNReal.ofReal_le_one.mpr (alive_le m y 0))

def remainder (u : B) (m : ℕ) (d : ℝ) :=
  ∫⁻ x, permanent m (drift d (readAt u x)) ∂Pstd

theorem remainder_finite (u : B) (m : ℕ) (d : ℝ) : remainder u m d ≠ ∞ := by
  refine ne_top_of_le_ne_top (residue_finite u m 0 d) (lintegral_mono fun x => ?_)
  exact iInf_le (fun n => ENNReal.ofReal (alive m (drift d (readAt u x)) n)) 0

theorem residue_limit (u : B) (m : ℕ) (d : ℝ) :
    Tendsto (residue u m d) atTop (𝓝 (remainder u m d)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => (alive_read u m n d).ennreal_ofReal)
    (fun n => ae_of_all _ fun x => ENNReal.ofReal_le_one.mpr (alive_le _ _ _)) (by simp)
  filter_upwards with x
  exact tendsto_atTop_iInf (show Antitone (fun n =>
    ENNReal.ofReal (alive m (drift d (readAt u x)) n)) from
      fun i j h => ENNReal.ofReal_le_ofReal (alive_anti _ _ h))

theorem remainder_zero (u : B) (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    remainder u m d = 0 := by
  obtain ⟨C,hf,h⟩ := survival_two m
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (0+1/√(n:ℝ))*C) atTop (𝓝 0) := by
    have he := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (0:ℝ))).add (sqrt_grows.inv_tendsto_atTop))) (Or.inr hf)
    simpa only [one_div,zero_add,ENNReal.ofReal_zero,zero_mul] using he
  refine le_antisymm (le_of_tendsto_of_tendsto
    ((residue_limit u m d).comp (tendsto_add_atTop_nat 1)) ht ?_) (zero_le _)
  filter_upwards [h] with n hn
  have he := hn u 0 le_rfl (by norm_num)
  rw [neg_zero] at he
  exact (residue_anti u m _ hd).trans he

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpSeries -/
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
local instance bCountPalmSharpSeries : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpSeries : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpSeries : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpSeries : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem rate_step (u : B) (m n : ℕ) (d : ℝ) :
    changeRate u m n d = quotient u m (n+1) d - quotient u m n d := by
  unfold changeRate quotient
  rw [flux_split u m n (-d),flux_split u m n d]
  ring

theorem rate_sum (u : B) (m : ℕ) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1/64) :
    (∑' n, changeRate u m n d) = (remainder u m (-d)).toReal / d := by
  have hs : Summable (fun n => changeRate u m n d) :=
    Summable.of_norm_bounded (expense_sum u m) (fun n => rate_bound _ _ _ hd hh)
  have h (v : ℝ) := (ENNReal.tendsto_toReal (remainder_finite u m v)).comp (residue_limit u m v)
  have ht := ((h (-d)).sub (h d)).div_const d
  rw [remainder_zero u m hd.le,ENNReal.toReal_zero,sub_zero] at ht
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (ht.congr' (Eventually.of_forall ?_))
  intro n
  simp only [rate_step,Finset.sum_range_sub (fun i => quotient u m i d) n]
  have he : quotient u m 0 d = 0 := by simp [quotient,residue,alive]
  rw [he,sub_zero]
  rfl

theorem rate_limit (u : B) (m n : ℕ) :
    ∃ v : ℝ, Tendsto (changeRate u m n) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨v,hv⟩ := quotient_limit u m (n+1)
  obtain ⟨w,hw⟩ := quotient_limit u m n
  exact ⟨v-w,(hv.sub hw).congr' (Eventually.of_forall fun d => (rate_step u m n d).symm)⟩

def derivativeRate (u : B) (m : ℕ) := ∑' n, (rate_limit u m n).choose

theorem sharp_asymptotic (u : B) (m : ℕ) :
    Tendsto (fun d => (remainder u m (-d)).toReal / d)
      (𝓝[>] (0:ℝ)) (𝓝 (derivativeRate u m)) := by
  have h : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d ≤ 1/64 :=
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and (eventually_le_nhds (by norm_num : (0:ℝ) < 1/64) |>.filter_mono
      nhdsWithin_le_nhds)
  have ht := tendsto_tsum_of_dominated_convergence (f := fun d n => changeRate u m n d)
    (expense_sum u m) (fun n => (rate_limit u m n).choose_spec)
    (h.mono fun d hd n => rate_bound u m n hd.1 hd.2)
  exact ht.congr' (h.mono fun d hd => rate_sum u m hd.1 hd.2)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpDensityLimit -/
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
local instance bCountPalmSharpDensityLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDensityLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDensityLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDensityLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def massDensity (m : ℕ) (d : ℝ) (u : B) :=
  ENNReal.ofReal (1/(2*d)) * remainder u m (-d)

theorem massDensity_real (m : ℕ) (d : ℝ) (u : B) (hd : 0 < d) :
    massDensity m d u = ENNReal.ofReal ((remainder u m (-d)).toReal / d / 2) := by
  rw [massDensity,← ENNReal.ofReal_toReal (remainder_finite u m (-d)),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

theorem density_limit (m : ℕ) (u : B) :
    Tendsto (fun d => massDensity m d u) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (derivativeRate u m/2))) := by
  refine (ENNReal.tendsto_ofReal ((sharp_asymptotic u m).div_const 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (massDensity_real m d u hd).symm

theorem remainder_survival (m : ℕ) (d : ℝ) (u : B) :
    remainder u m (-d) ≤ Pstd (readAt u ⁻¹' survive (m+1) d) := by
  rw [← lintegral_indicator_one (readAt_meas u (survive_meas _ _))]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases h : x ∈ readAt u ⁻¹' survive (m+1) d
  · rw [indicator_of_mem h]
    exact permanent_le _ _
  rw [indicator_of_notMem h]
  change ¬ ∀ i, readAt u x i ≤ fence (m+1) i + d*i at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  unfold permanent
  refine (iInf_le _ (i+1)).trans (le_of_eq (ENNReal.ofReal_of_nonpos (le_of_not_gt ?_)))
  intro hh
  have he := alive_below hh (Nat.lt_succ_self i)
  unfold drift fence at he
  unfold fence at hi
  push_cast at hi
  linarith

theorem density_bounded (m : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ u, massDensity m d u ≤ C := by
  obtain ⟨C,hf,h⟩ := survival_linear (m+1)
  refine ⟨C,hf,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)
    |>.filter_mono nhdsWithin_le_nhds)] with d hd hh u
  have hp : 0 < d := hd
  refine (mul_le_mul_of_nonneg_left ((remainder_survival m d u).trans (h u d hp hh))
    (zero_le (ENNReal.ofReal (1/(2*d))))).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_of_le_one_left (zero_le _)
  apply ENNReal.ofReal_le_one.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpRoot -/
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
local instance bCountPalmSharpRoot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRoot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRoot : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRoot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def veil (m : ℕ) (d : ℝ) (p : B × Ω) := permanent m (drift (-d) (readNet p))

theorem veil_meas (m : ℕ) (d : ℝ) : Measurable (veil m d) :=
  (permanent_meas m).comp (measurable_pi_lambda _ fun j => (readNet_meas j).add_const _)

theorem veil_seen (m : ℕ) (d : ℝ) (x : Ω) (z : B) :
    veil m d (netProbes.seen (x,z)) = permanent m (drift (-d) (readAt z x)) := by
  have h : readNet (netProbes.seen (x,z)) = readAt z x := by
    funext i
    simp only [readNet,Probes.seen,netProbes,Nat.unpair_pair]
    rfl
  rw [veil,h]

theorem veil_full (m : ℕ) (d : ℝ) {p : B × Ω} (h : p ∈ goodRoot m d) :
    veil m d p = 1 := by
  apply le_antisymm (permanent_le _ _)
  apply le_iInf
  intro n
  have he : ∀ i < n, drift (-d) (readNet p) i ≤ fence m i := by
    intro i _
    unfold drift
    linarith [show readNet p i ≤ fence m i + d*i from h i]
  rw [alive_full he,ENNReal.ofReal_one]

theorem massDensity_meas (m : ℕ) (d : ℝ) : Measurable (massDensity m d) := by
  have hm : Measurable (fun p : B × Ω => veil m d (netProbes.seen (p.2,p.1))) :=
    (veil_meas m d).comp (netProbes.seen_meas.comp measurable_swap)
  have h : Measurable (fun u : B => ∫⁻ x, veil m d (netProbes.seen (x,u)) ∂Pstd) :=
    Measurable.lintegral_prod_right (f := fun (u : B) (x : Ω) => veil m d (netProbes.seen (x,u))) hm
  simp only [veil_seen] at h
  exact measurable_const.mul h

def limitingDensity (m : ℕ) (z : B) := ENNReal.ofReal (derivativeRate z m/2)

theorem density_integral (m : ℕ) (μ : Measure B) [IsFiniteMeasure μ] :
    Tendsto (fun d => ∫⁻ z, massDensity m d z ∂μ) (𝓝[>] 0)
      (𝓝 (∫⁻ z, limitingDensity m z ∂μ)) ∧ (∫⁻ z, limitingDensity m z ∂μ) ≠ ∞ := by
  obtain ⟨C,hf,h⟩ := density_bounded m
  have hb : (∫⁻ _ : B, C ∂μ) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hf (measure_ne_top _ _)
  constructor
  · exact tendsto_lintegral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall (massDensity_meas m)) (h.mono fun _ hd => ae_of_all _ hd)
      hb (ae_of_all _ (density_limit m))
  exact ne_top_of_le_ne_top hb (lintegral_mono fun u =>
    le_of_tendsto (density_limit m u) (h.mono fun _ hd => hd u))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpPrefix -/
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
local instance bCountPalmSharpPrefix : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpPrefix : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpPrefix : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpPrefix : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def firstGrid (N : ℕ) := RadialPairMoment.point (-π + exp (-(N:ℝ))/2)

theorem firstGrid_zero {i N : ℕ} (hi : i ≤ N) : gridIndex i (firstGrid N) = 0 := by
  have h : -π + exp (-(N:ℝ))/2 ∈ Ioc (-π) (-π + 2*π) := by
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) N))
    exact ⟨by linarith [exp_pos (-(N:ℝ))],by linarith [Real.pi_gt_three]⟩
  unfold gridIndex firstGrid RadialPairMoment.point
  dsimp only
  rw [Complex.arg_exp_mul_I,(toIocMod_eq_self (mul_pos two_pos Real.pi_pos)).mpr h,show -π+exp (-(N:ℝ))/2+π = exp (-(N:ℝ))/2 by ring]
  apply Nat.floor_eq_zero.mpr
  rw [div_mul_eq_mul_div,← exp_add]
  have h' : (i:ℝ) ≤ N := by exact_mod_cast hi
  linarith [exp_le_one_iff.mpr (show -(N:ℝ)+i ≤ 0 by linarith)]

def baseRay := RadialPairMoment.point (-π)

theorem firstGrid_path {i N : ℕ} (hi : i ≤ N) (x : Ω) :
    readAt (firstGrid N) x i = pathAt baseRay x i := by
  simp [readAt,nearProbe,gridRead,gridPt,firstGrid_zero hi,pathAt,baseRay]

theorem ray_path_law (u : B) :
    (Pstd).map (pathAt u) = (Pstd).map (pathAt baseRay) := by
  have h (v : B) : (Pstd).map (pathAt v) = (Pstd).map (fun x i => obs (radiusAt i : ℂ) x) := by
    have he := process_rotate v (fun i => (radiusAt i : ℂ)) (fun i => by
      rw [Complex.norm_real,Real.norm_of_nonneg (r_nonneg i)]
      exact r_lt _)
    simpa only [pathAt,pt,mul_comm v.val] using he
  exact (h u).trans (h _).symm

theorem alive_eq_of_initial {n : ℕ} {y z : Ω} (m : ℕ) (h : ∀ i < n, y i = z i) :
    alive m y n = alive m z n :=
  le_antisymm (alive_order fun i hi => (h i hi).ge) (alive_order fun i hi => (h i hi).le)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpRayStep -/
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
local instance bCountPalmSharpRayStep : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRayStep : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRayStep : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRayStep : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def rayStep (m n : ℕ) (d : ℝ) := changeRate (firstGrid n) m n d

def raySlope (m : ℕ) := ∑' n, (rate_limit (firstGrid n) m n).choose

theorem rayExpense_sum (m : ℕ) :
    Summable (fun n => 128 * (expense (firstGrid n) m n).toReal) := by
  have hg : Summable (fun n : ℕ => chargeConst m * (n:ℝ)^(-19/16:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  apply Summable.mul_left
  apply Summable.of_norm_bounded_eventually_nat hg
  filter_upwards [charge_decay m] with n hn
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hn (firstGrid n))
  have hp : 0 ≤ chargeConst m := by unfold chargeConst constantRate; positivity
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

theorem ray_total_limit (m : ℕ) :
    Tendsto (fun d => ∑' n, rayStep m n d) (𝓝[>] (0:ℝ)) (𝓝 (raySlope m)) := by
  apply tendsto_tsum_of_dominated_convergence (rayExpense_sum m)
    (fun n => (rate_limit (firstGrid n) m n).choose_spec)
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)
    |>.filter_mono nhdsWithin_le_nhds)] with d hd hh n
  exact rate_bound _ _ _ hd hh

def rayResidue (m : ℕ) (d : ℝ) (n : ℕ) :=
  ∫⁻ x, ENNReal.ofReal (alive m (drift d (pathAt baseRay x)) n) ∂Pstd

theorem rayResidue_eq (m : ℕ) (d : ℝ) {n N : ℕ} (hn : n ≤ N+1) :
    rayResidue m d n = residue (firstGrid N) m d n := by
  refine lintegral_congr fun x => congrArg ENNReal.ofReal (alive_eq_of_initial m ?_)
  intro i hi
  rw [drift,drift,firstGrid_path (by omega : i ≤ N)]

def rayFraction (m n : ℕ) (d : ℝ) :=
  ((rayResidue m (-d) n).toReal - (rayResidue m d n).toReal)/d

theorem rayStep_eq (m n : ℕ) (d : ℝ) :
    rayStep m n d = rayFraction m (n+1) d - rayFraction m n d := by
  unfold rayStep rayFraction
  rw [rayResidue_eq m _ (le_refl (n+1)),rayResidue_eq m _ (le_refl (n+1)),
    rayResidue_eq m _ (Nat.le_succ n),rayResidue_eq m _ (Nat.le_succ n)]
  exact rate_step _ _ _ _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpRayLimit -/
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
local instance bCountPalmSharpRayLimit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRayLimit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRayLimit : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRayLimit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def rayRemainder (m : ℕ) (d : ℝ) :=
  ∫⁻ x, permanent m (drift d (pathAt baseRay x)) ∂Pstd

theorem rayRemainder_finite (m : ℕ) (d : ℝ) : rayRemainder m d ≠ ∞ := by
  refine ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (show rayResidue m d 0 ≤ 1 by simp [rayResidue,alive])) (lintegral_mono fun x => ?_)
  exact iInf_le (fun n => ENNReal.ofReal (alive m (drift d (pathAt baseRay x)) n)) 0

theorem rayResidue_limit (m : ℕ) (d : ℝ) :
    Tendsto (rayResidue m d) atTop (𝓝 (rayRemainder m d)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => ((alive_meas m n).comp (show Measurable (fun x => drift d (pathAt baseRay x)) from measurable_pi_lambda _ fun _ => (obs_meas _).add_const _)).ennreal_ofReal)
    (fun n => ae_of_all _ fun x => ENNReal.ofReal_le_one.mpr (alive_le _ _ _)) (by simp)
  filter_upwards with x
  exact tendsto_atTop_iInf (show Antitone (fun n =>
    ENNReal.ofReal (alive m (drift d (pathAt baseRay x)) n)) from
      fun i j h => ENNReal.ofReal_le_ofReal (alive_anti _ _ h))

theorem rayRemainder_zero (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    rayRemainder m d = 0 := by
  obtain ⟨C,hf,h⟩ := survival_two m
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (0+1/√(n:ℝ))*C) atTop (𝓝 0) := by
    have he := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (0:ℝ))).add (sqrt_grows.inv_tendsto_atTop))) (Or.inr hf)
    simpa only [one_div,zero_add,ENNReal.ofReal_zero,zero_mul] using he
  refine le_antisymm (le_of_tendsto_of_tendsto
    ((rayResidue_limit m d).comp (tendsto_add_atTop_nat 1)) ht ?_) (zero_le _)
  filter_upwards [h] with n hn
  have he := hn (firstGrid n) 0 le_rfl (by norm_num)
  rw [neg_zero] at he
  change rayResidue m d (n+1) ≤ _
  rw [rayResidue_eq m _ (le_refl (n+1))]
  exact (residue_anti (firstGrid n) m _ hd).trans he


theorem rayStep_sum (m : ℕ) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1/64) :
    (∑' n, rayStep m n d) = (rayRemainder m (-d)).toReal / d := by
  have hs : Summable (fun n => rayStep m n d) :=
    Summable.of_norm_bounded (rayExpense_sum m) (fun n => rate_bound _ _ _ hd hh)
  have h (v : ℝ) := (ENNReal.tendsto_toReal (rayRemainder_finite m v)).comp (rayResidue_limit m v)
  have ht := ((h (-d)).sub (h d)).div_const d
  rw [rayRemainder_zero m hd.le,ENNReal.toReal_zero,sub_zero] at ht
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (ht.congr' (Eventually.of_forall ?_))
  intro n
  simp only [rayStep_eq,Finset.sum_range_sub (fun i => rayFraction m i d) n]
  have he : rayFraction m 0 d = 0 := by simp [rayFraction,rayResidue,alive]
  rw [he,sub_zero]
  rfl

theorem ray_asymptotic (m : ℕ) :
    Tendsto (fun d => (rayRemainder m (-d)).toReal / d) (𝓝[>] (0:ℝ)) (𝓝 (raySlope m)) := by
  apply (ray_total_limit m).congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)
    |>.filter_mono nhdsWithin_le_nhds)] with d hd hh
  exact rayStep_sum _ hd hh

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpRayPositive -/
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
local instance bCountPalmSharpRayPositive : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpRayPositive : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpRayPositive : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpRayPositive : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem rayFloor (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (1-exp (-(d*(m+4)))) ≤ rayRemainder m (-d) := by
  refine (ray_lower _ hd.le baseRay).trans ?_
  have hm : Measurable (pathAt baseRay) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [← lintegral_indicator_one (hm (safe_meas _ _))]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ pathAt baseRay ⁻¹' lineSafe (m+4) d
  · rw [indicator_of_mem h]
    apply le_iInf
    intro n
    have he : ∀ i < n, drift (-d) (pathAt baseRay x) i ≤ fence m i := by
      intro i _
      unfold drift fence
      linarith [show pathAt baseRay x i ≤ m+4+d*i from h i,slack_nonneg i]
    rw [alive_full he,ENNReal.ofReal_one]
    exact le_rfl
  rw [indicator_of_notMem h]
  exact zero_le _

theorem raySlope_lower (m : ℕ) : (m:ℝ)+4 ≤ raySlope m := by
  let b := (m:ℝ)+4
  have hb : 0 < b := by unfold b; positivity
  have ht : Tendsto (fun d : ℝ => b/(1+d*b)) (𝓝[>] 0) (𝓝 b) := by
    have h : ContinuousAt (fun d : ℝ => b/(1+d*b)) 0 := by fun_prop (disch := norm_num)
    simpa using h.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  refine le_of_tendsto_of_tendsto ht (ray_asymptotic m) ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have h : 0 < d := hd
  have he : 1-exp (-(d*b)) ≤ (rayRemainder m (-d)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (rayRemainder_finite m (-d))).mp (rayFloor m h)
  rw [le_div_iff₀ h]
  refine le_trans ?_ he
  rw [exp_neg,← one_div,le_sub_comm,div_le_iff₀ (exp_pos _)]
  have hx : 1 ≤ (1-b/(1+d*b)*d) * (1+d*b) := by
    field_simp
    linarith
  refine hx.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (d*b)]) ?_)
  apply sub_nonneg.mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpVeil -/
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
local instance bCountPalmSharpVeil : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpVeil : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpVeil : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpVeil : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def rayMask (m : ℕ) (d : ℝ) (p : B × Ω) := permanent m (drift (-d) p.2)

theorem rayMask_meas (m : ℕ) (d : ℝ) : Measurable (rayMask m d) :=
  (permanent_meas m).comp (measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_snd).add_const _)

theorem rayMask_average (m : ℕ) (d : ℝ) (u : B) :
    (∫⁻ x, rayMask m d (DiskDet.TripleAction.rays.seen (x,u)) ∂Pstd) = rayRemainder m (-d) := by
  let f := fun y => permanent m (drift (-d) y)
  have hm : Measurable f := (permanent_meas m).comp
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _)
  have hp (v : B) : Measurable (pathAt v) := measurable_pi_lambda _ fun _ => obs_meas _
  have he := congrArg (fun μ => ∫⁻ y, f y ∂μ) (ray_path_law u)
  dsimp only at he
  rw [lintegral_map hm (hp u),lintegral_map hm (hp baseRay)] at he
  exact he

def rayWeight (m : ℕ) (a : ℝ) (p : Ω × B) :=
  rayMask m (2-a) (DiskDet.TripleAction.rays.cleared a 1 p)

theorem rayWeight_meas (m : ℕ) (a : ℝ) : Measurable (rayWeight m a) :=
  (rayMask_meas m _).comp (DiskDet.TripleAction.rays.cleared_meas a 1)

theorem rayWeight_le (m : ℕ) (a : ℝ) (x : Ω) (z : B) :
    rayWeight m a (x,z) ≤ 1 := permanent_le _ _

theorem weight_full {m : ℕ} {a : ℝ} (ha : 0 ≤ a) {x : Ω}
    {z : B} (hx : z ∈ confined (m+4) x) :
    rayWeight m a (x,z) = 1 := by
  refine le_antisymm (rayWeight_le _ _ _ _) (le_iInf fun n => ?_)
  let y := drift (-(2-a)) (DiskDet.TripleAction.rays.cleared a 1 (x,z)).2
  have h : ∀ i < n, y i ≤ fence m i := by
    intro i _
    change pathAt z x i - a/2*K (pt i z) (ray 1 z) + -(2-a)*i ≤ fence m i
    unfold fence
    nlinarith [show pathAt z x i ≤ m+4+2*i from hx i,slack_nonneg i,
      mul_le_mul_of_nonneg_left (root_lower i z) ha]
  change 1 ≤ ENNReal.ofReal (alive m y n)
  rw [alive_full h,ENNReal.ofReal_one]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpIntensity -/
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
local instance bCountPalmSharpIntensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpIntensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpIntensity : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpIntensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def localized (m : ℕ) (b : ℝ) (s : Set B) {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :=
  ∫⁻ z in s, rayWeight m b (x,z) ∂(scaledChaos ha hb x : Measure B)

theorem localized_meas (m : ℕ) (b : ℝ) {s : Set B} (hs : MeasurableSet s)
    {a : ℝ} (ha : 0 < a) (hb : a < 2) : Measurable (localized m b s ha hb) := by
  have he : localized m b s ha hb = fun x =>
      ∫⁻ z, (Prod.snd ⁻¹' s).indicator (rayWeight m b) (x,z) ∂(scaledChaos ha hb x : Measure B) := by
    ext x
    rw [localized,← lintegral_indicator hs]
    rfl
  rw [he]
  exact root_int_meas (scaled_meas ha hb) ((rayWeight_meas _ _).indicator (measurable_snd hs))

def rayDensity (m : ℕ) (d : ℝ) := ENNReal.ofReal (1/(2*d)) * rayRemainder m (-d)

theorem localized_mean (m : ℕ) {s : Set B} (hs : MeasurableSet s)
    {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (∫⁻ x, localized m a s ha hb x ∂Pstd) = rayDensity m (2-a) * mCircle s := by
  let F := (Prod.fst ⁻¹' s).indicator (rayMask m (2-a))
  have hm : Measurable F := (rayMask_meas _ _).indicator (measurable_fst hs)
  have h (x : Ω) : localized m a s ha hb x =
      (criticalScale a : ℝ≥0∞) * ∫⁻ z, F (DiskDet.TripleAction.rays.cleared a 1 (x,z))
        ∂(sub_limit ha hb x : Measure B) := by
    have he : (scaledChaos ha hb x : Measure B) =
        (criticalScale a : ℝ≥0∞) • (sub_limit ha hb x : Measure B) := rfl
    rw [localized,← lintegral_indicator hs,he,lintegral_smul_measure]
    rfl
  have hi (z : B) : (∫⁻ x, F (DiskDet.TripleAction.rays.seen (x,z)) ∂Pstd) =
      s.indicator (fun _ => rayRemainder m (-(2-a))) z := by
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz,← rayMask_average m (2-a) z]
      exact lintegral_congr fun x => indicator_of_mem
        (show DiskDet.TripleAction.rays.seen (x,z) ∈ Prod.fst ⁻¹' s from hz) _
    rw [indicator_of_notMem hz,← lintegral_zero (μ := Pstd)]
    exact lintegral_congr fun x => indicator_of_notMem
      (show DiskDet.TripleAction.rays.seen (x,z) ∉ Prod.fst ⁻¹' s from hz) _
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    DiskDet.TripleAction.rays.rooted_integral ha hb hm]
  simp_rw [hi]
  rw [lintegral_indicator hs,setLIntegral_const,← mul_assoc]
  rfl

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpMaskBound -/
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
local instance bCountPalmSharpMaskBound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpMaskBound : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpMaskBound : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpMaskBound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def underRay (a : ℝ) (x : Ω) (z : B) :=
  drift (-(2-a)) (DiskDet.TripleAction.rays.cleared a 1 (x,z)).2

theorem underRay_gap {a : ℝ} (ha : a ≤ 2) (x : Ω) (z : B) (i : ℕ) :
    underRay 2 x z i ≤ underRay a x z i ∧ underRay a x z i ≤ underRay 2 x z i + 2*(2-a) := by
  have hh (b : ℝ) : underRay b x z i =
    pathAt z x i - b/2*K (pt i z) (ray 1 z) + -(2-b)*i := rfl
  rw [hh,hh]
  have hp := sub_nonneg.mpr ha
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (root_lower i z) hp]
  nlinarith [mul_le_mul_of_nonneg_left (ray_time (r := 1) ⟨zero_le_one,le_rfl⟩ i z z) hp]

theorem weight_order (m : ℕ) {a : ℝ} (ha : a ≤ 2) (x : Ω) (z : B) :
    rayWeight m a (x,z) ≤ rayWeight m 2 (x,z) := by
  change permanent m (underRay a x z) ≤ permanent m (underRay 2 x z)
  exact iInf_mono fun n => ENNReal.ofReal_le_ofReal
    (alive_order fun i _ => (underRay_gap ha x z i).1)

theorem weight_support (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (x : Ω) (z : B)
    (h : 0 < rayWeight m 2 (x,z)) : rayWeight (m+5) a (x,z) = 1 := by
  refine le_antisymm (rayWeight_le _ _ _ _) (le_iInf fun n => ?_)
  have he : ∀ i < n, underRay a x z i ≤ fence (m+5) i := by
    intro i _
    have ht : 0 < ENNReal.ofReal (alive m (underRay 2 x z) (i+1)) :=
      lt_of_lt_of_le h (iInf_le (fun j => ENNReal.ofReal (alive m (underRay 2 x z) j)) (i+1))
    have hu := alive_below (ENNReal.ofReal_pos.mp ht) (Nat.lt_succ_self i)
    unfold fence at hu ⊢
    push_cast
    linarith [(underRay_gap hb x z i).2]
  change 1 ≤ ENNReal.ofReal (alive (m+5) (underRay a x z) n)
  rw [alive_full he,ENNReal.ofReal_one]

theorem weight_gap (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (x : Ω) (z : B) :
    rayWeight m 2 (x,z) ≤ rayWeight m a (x,z) + ENNReal.ofReal (2*(2-a))*rayWeight (m+5) a (x,z) := by
  rcases eq_zero_or_pos (rayWeight m 2 (x,z)) with h|h
  · exact h.le.trans (zero_le _)
  rw [weight_support m ha hb x z h,mul_one]
  change permanent m (underRay 2 x z) ≤ permanent m (underRay a x z) + _
  unfold permanent
  rw [ENNReal.iInf_add]
  have hp : 0 ≤ 2*(2-a) := by linarith
  refine iInf_mono fun n => ?_
  rw [← ENNReal.ofReal_add (alive_pos _ _ _) hp]
  exact ENNReal.ofReal_le_ofReal (alive_compare hp m n fun i _ => (underRay_gap hb x z i).2)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpSandwich -/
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
local instance bCountPalmSharpSandwich : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpSandwich : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpSandwich : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpSandwich : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem localized_compare (m : ℕ) (s : Set B) {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :
    localized m a s ha hb x ≤ localized m 2 s ha hb x ∧
    localized m 2 s ha hb x ≤ localized m a s ha hb x +
      ENNReal.ofReal (2*(2-a)) * localized (m+5) a s ha hb x := by
  refine ⟨lintegral_mono (fun z => weight_order m hb.le x z),?_⟩
  unfold localized
  have hm : Measurable (fun z => rayWeight m a (x,z)) :=
    (rayWeight_meas _ _).comp measurable_prodMk_left
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left hm]
  exact lintegral_mono fun z => weight_gap m ha.le hb.le x z

theorem mean_sandwich (m : ℕ) {s : Set B} (hs : MeasurableSet s)
    {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    rayDensity m (2-a)*mCircle s ≤ (∫⁻ x, localized m 2 s ha hb x ∂Pstd) ∧
    (∫⁻ x, localized m 2 s ha hb x ∂Pstd) ≤ rayDensity m (2-a)*mCircle s +
      ENNReal.ofReal (2*(2-a)) * (rayDensity (m+5) (2-a)*mCircle s) := by
  rw [← localized_mean m hs ha hb,← localized_mean (m+5) hs ha hb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (localized_meas m a hs ha hb)]
  exact ⟨lintegral_mono fun x => (localized_compare _ _ _ _ x).1,
    lintegral_mono fun x => (localized_compare _ _ _ _ x).2⟩

theorem localized_exact : ∀ᵐ x ∂Pstd, ∀ᶠ m : ℕ in atTop, ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2),
    ∀ s : Set B, localized m 2 s ha hb x = (scaledChaos ha hb x : Measure B) s := by
  filter_upwards [confined_full] with x hx
  obtain ⟨M,hM⟩ := hx
  filter_upwards [eventually_ge_atTop M] with m hm a ha hb s
  have he (z : B) : rayWeight m 2 (x,z) = 1 := by
    apply weight_full (by norm_num)
    have hc : (M:ℝ) ≤ m := by exact_mod_cast hm
    rw [hM _ (by linarith)]
    exact mem_univ _
  simp only [localized,he,setLIntegral_const,one_mul]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpFirstMoment -/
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
local instance bCountPalmSharpFirstMoment : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpFirstMoment : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpFirstMoment : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpFirstMoment : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem rayDensity_limit (m : ℕ) : Tendsto (rayDensity m) (𝓝[>] 0)
    (𝓝 (ENNReal.ofReal (raySlope m / 2))) := by
  refine (ENNReal.tendsto_ofReal ((ray_asymptotic m).div_const 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have h : 0 < d := hd
  rw [rayDensity,← ENNReal.ofReal_toReal (rayRemainder_finite m (-d)),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

theorem fixed_first_moment (m : ℕ) {s : Set B} (hs : MeasurableSet s)
    {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hb : ∀ i, β i < 2) (hβ : Tendsto β atTop (𝓝 2)) :
    Tendsto (fun i => ∫⁻ x, localized m 2 s (hp i) (hb i) x ∂Pstd) atTop
      (𝓝 (ENNReal.ofReal (raySlope m/2) * mCircle s)) := by
  have hd : Tendsto (fun i => 2-β i) atTop (𝓝 0) := by simpa using hβ.const_sub 2
  have ht : Tendsto (fun i => 2-β i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall (fun i => sub_pos.mpr (hb i))⟩
  have he (k : ℕ) := ENNReal.Tendsto.mul_const ((rayDensity_limit k).comp ht)
    (Or.inr (measure_ne_top mCircle s))
  have hz := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (hd.const_mul 2))
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top mCircle s)))
    (he (m+5)) (Or.inr ENNReal.ofReal_ne_top)
  have hu := (he m).add hz
  rw [mul_zero,ENNReal.ofReal_zero,zero_mul,add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (he m) hu
    (fun i => (mean_sandwich m hs (hp i) (hb i)).1)
    (fun i => (mean_sandwich m hs (hp i) (hb i)).2)

theorem first_positive (m : ℕ) : (m:ℝ)/2+2 ≤ raySlope m/2 := by linarith [raySlope_lower m]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
