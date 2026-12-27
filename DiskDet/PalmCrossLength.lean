import DiskDet.PalmCrossFar

/-! ## PalmCrossScale -/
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
local instance bCountPalmCrossScale : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossScale : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossScale : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossScale : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def chargePrice (a : ℝ) := 1 / (2*(2-a))

def deepPair (a b : ℝ) (N : ℕ) := log (chargePrice a) + log (chargePrice b) ≤ deficit a b * N

theorem chargePrice_pos {a : ℝ} (ha : a < 2) : 0 < chargePrice a :=
  one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr ha))

theorem deep_residual {a b : ℝ} {N : ℕ} (m : ℕ) (ha : a < 2) (hb : b < 2) (hd : deepPair a b N) :
    (criticalScale a:ℝ≥0∞) * criticalScale b * residual m a b N ≤
    ENNReal.ofReal (exp ((m:ℝ)+6)) := by
  change ENNReal.ofReal (chargePrice a) * ENNReal.ofReal (chargePrice b) * _ ≤ _
  have h := chargePrice_pos ha
  have k := chargePrice_pos hb
  unfold residual
  rw [← ENNReal.ofReal_mul h.le,← ENNReal.ofReal_mul (mul_pos h k).le]
  apply ENNReal.ofReal_le_ofReal
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (mul_pos h k).ne' (exp_pos _).ne',log_mul h.ne' k.ne',log_exp]
  unfold deepPair at hd
  linarith

theorem deep_self {a : ℝ} {N : ℕ} (ha : a < 2)
    (hn : 4 * log (chargePrice a) / (2-a)^2 ≤ N) : deepPair a a N := by
  have h := (div_le_iff₀ (pow_pos (sub_pos.mpr ha) 2)).mp hn
  unfold deepPair deficit
  linear_combination h / 2

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDense -/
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
local instance bCountPalmCrossDense : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDense : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDense : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDense : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def underWall (m : ℕ) := {x : Ω | ∀ k, denseSeq B k ∈ confined (m:ℝ) x}

theorem underWall_meas (m : ℕ) : MeasurableSet (underWall m) := by
  unfold underWall
  rw [setOf_forall]
  exact MeasurableSet.iInter fun k =>
    (measurable_id.prodMk (measurable_const (a := denseSeq B k))) (confined_joint m)

theorem underWall_full {m : ℕ} {x : Ω} (hx : x ∉ exceptional) (hw : x ∈ underWall m) :
    confined (m:ℝ) x = univ := by
  refine eq_univ_of_forall fun z i => ?_
  have ht := (DiskDet.TripleAction.rays.cont_obs hx i).continuousAt.tendsto.comp (approach_limit z)
  exact le_of_tendsto ht (Eventually.of_forall fun n => hw (approach n z) i)

theorem outside_wall : Tendsto (fun m => Pstd (underWall m)ᶜ) atTop (𝓝 0) := by
  have hm : Antitone (fun m => (underWall m)ᶜ) := by
    intro i j h
    refine compl_subset_compl.mpr fun x hx k l => ?_
    exact (hx k l).trans (add_le_add (Nat.cast_le.mpr h) le_rfl)
  have ht := tendsto_measure_iInter_atTop (μ := Pstd)
    (fun m => (underWall_meas m).compl.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have he : Pstd (⋂ m, (underWall m)ᶜ) = 0 := by
    apply measure_mono_null _ (ae_iff.mp confined_full)
    intro x hx h
    obtain ⟨m,hm'⟩ := h
    exact mem_iInter.mp hx m (fun k => by rw [hm' _ le_rfl];exact mem_univ _)
  rw [he] at ht
  exact ht

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossMass -/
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
local instance bCountPalmCrossMass : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossMass : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossMass : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossMass : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def capPairs (μ ν : FiniteMeasure B) (N : ℕ) :=
  ((μ : Measure B).prod (ν : Measure B)) {p | closePair N p}

theorem capPairs_eq (μ ν : FiniteMeasure B) (N : ℕ) :
    capPairs μ ν N = ∫⁻ w, (ν : Measure B) (cap w (exp (-(N:ℝ)))) ∂(μ : Measure B) :=
  Measure.prod_apply (close_meas N)

theorem capPairs_meas {μ ν : Ω → FiniteMeasure B} (hm : Measurable μ) (hn : Measurable ν)
    (N : ℕ) : Measurable (fun x => capPairs (μ x) (ν x) N) := by
  simp_rw [capPairs_eq]
  let κ : Kernel (Ω × B) B :=
    ⟨fun p => (ν p.1 : Measure B), measurable_subtype_coe.comp (hn.comp measurable_fst)⟩
  have hi (p : Ω × B) : IsFiniteMeasure (κ p) := by
    change IsFiniteMeasure (ν p.1 : Measure B)
    infer_instance
  have hs : MeasurableSet {p : (Ω × B) × B | closePair N (p.1.2,p.2)} :=
    ((measurable_fst.snd).prodMk measurable_snd) (close_meas N)
  exact root_int_meas hm (F := fun p => (ν p.1 : Measure B) (cap p.2 (exp (-(N:ℝ)))))
    (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs hi)

theorem scaled_pair {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)
    (N : ℕ) (x : Ω) :
    capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N =
    (criticalScale a : ℝ≥0∞) * criticalScale b * capPairs (sub_limit ha hb x) (sub_limit hc hd x) N := by
  unfold capPairs
  change (((criticalScale a : ℝ≥0∞) • (sub_limit ha hb x : Measure B)).prod
    ((criticalScale b : ℝ≥0∞) • (sub_limit hc hd x : Measure B))) _ = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossWall -/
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
local instance bCountPalmCrossWall : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossWall : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossWall : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossWall : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)

theorem underWall_bound (m N : ℕ) :
    (∫⁻ x in underWall m, capPairs (sub_limit ha hb x) (sub_limit hc hd x) N ∂Pstd) ≤
    nearby ha hb hc hd m m N := by
  rw [← lintegral_indicator (underWall_meas m)]
  apply lintegral_mono_ae
  filter_upwards [regular_ae] with x hx
  by_cases h : x ∈ underWall m
  · rw [indicator_of_mem h,capPairs_eq]
    simp only [underWall_full hx h,Measure.restrict_univ,inter_univ,le_refl]
  rw [indicator_of_notMem h]
  exact zero_le _

def wallRate (m N : ℕ) := ENNReal.ofReal (exp ((m:ℝ)+6)) * remainderRate m N

theorem wallRate_zero (m : ℕ) : Tendsto (wallRate m) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul (remainderRate_zero m)
    (Or.inr (ENNReal.ofReal_ne_top (r := exp ((m:ℝ)+6))))

theorem scaled_underWall (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    3 ≤ a+b → deepPair a b N →
    (∫⁻ x in underWall m, capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N ∂Pstd) ≤
    wallRate m N := by
  filter_upwards [nearby_bound m] with N hn a b ha hb hc hd hl he
  simp_rw [scaled_pair]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) (by finiteness))]
  have hh := (underWall_bound ha hb hc hd m N).trans (hn ha hb hc hd le_rfl hl)
  refine (mul_le_mul_of_nonneg_left hh (zero_le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (deep_residual m hb hd he) (zero_le _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossEscape -/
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
local instance bCountPalmCrossEscape : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossEscape : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossEscape : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossEscape : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem scaled_close (ε τ : ℝ≥0∞) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    3 ≤ a+b → deepPair a b N →
    Pstd {x | τ ≤ capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N} ≤ ε := by
  have hp : 0 < ε/2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp outside_wall _ hp).exists
  filter_upwards [scaled_underWall m,(wallRate_zero m).eventually
    (gt_mem_nhds (ENNReal.mul_pos hτ.ne' hp.ne'))] with N hn ht a b ha hb hc hd hl he
  let E := {x | τ ≤ capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N}
  have hf := capPairs_meas (scaled_meas ha hb) (scaled_meas hc hd) N
  have hs : MeasurableSet E := measurableSet_le measurable_const hf
  have hh : Pstd (E ∩ underWall m) ≤ ε/2 := by
    rw [← Measure.restrict_apply hs]
    have hu := (mul_meas_ge_le_lintegral (μ := (Pstd).restrict (underWall m))
      hf τ).trans (hn ha hb hc hd hl he)
    exact le_of_not_gt fun h => ht.not_ge ((mul_le_mul_of_nonneg_left h.le (zero_le _)).trans hu)
  have hi : E ⊆ E ∩ underWall m ∪ (underWall m)ᶜ :=
    fun x h => (em (x ∈ underWall m)).imp_left fun k => ⟨h,k⟩
  exact (measure_mono hi).trans ((measure_union_le _ _).trans
    ((add_le_add hh hm).trans (ENNReal.add_halves _).le))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossGram -/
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
local instance bCountPalmCrossGram : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossGram : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossGram : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossGram : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)

def wallValue (m : ℕ) (x : Ω) := ((scaledChaos ha hb x : Measure B) (confined m x)).toReal

def gram (m : ℕ) (a b : ℝ) :=
  (criticalScale a:ℝ≥0∞) * criticalScale b *
    ∫⁻ w, ∫⁻ z, crossDensity a b m m (w,z) ∂mCircle ∂mCircle

theorem wallValue_pos (m : ℕ) (x : Ω) : 0 ≤ wallValue ha hb m x := ENNReal.toReal_nonneg

theorem wallValue_meas (m : ℕ) : Measurable (wallValue ha hb m) :=
  (measurable_const (a := (criticalScale a : ℝ≥0∞)) |>.mul (trapped_meas ha hb m)).ennreal_toReal

theorem gram_eq (m : ℕ) : gram m a b =
    ∫⁻ x, ENNReal.ofReal (wallValue ha hb m x * wallValue hc hd m x) ∂Pstd := by
  rw [gram,← trapped_moment ha hb hc hd,← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top (by finiteness) (by finiteness))]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (wallValue_pos _ _ _ _),wallValue,wallValue,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change _ = ((criticalScale a:ℝ≥0∞)*trapped ha hb m x)*((criticalScale b:ℝ≥0∞)*trapped hc hd m x)
  exact mul_mul_mul_comm _ _ _ _

include ha hb hc hd in
theorem gram_finite (m : ℕ) (hl : 3 ≤ a+b) : gram m a b ≠ ∞ := by
  obtain ⟨C,hC,hh⟩ := trapped_bound m
  rw [gram,← trapped_moment ha hb hc hd]
  exact ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top hC (hh ha hb hc hd le_rfl hl))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossHilbert -/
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
local instance bCountPalmCrossHilbert : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossHilbert : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossHilbert : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossHilbert : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)

open scoped InnerProductSpace

theorem wall_two (m : ℕ) (hl : 3 ≤ a+a) : MemLp (wallValue ha hb m) 2 Pstd := by
  rw [memLp_two_iff_integrable_sq (wallValue_meas ha hb m).aestronglyMeasurable]
  have hf := gram_finite ha hb ha hb m hl
  rw [gram_eq ha hb ha hb] at hf
  have hg := integrable_toReal_of_lintegral_ne_top
    ((wallValue_meas ha hb m).mul (wallValue_meas ha hb m)).ennreal_ofReal.aemeasurable hf
  simpa only [ENNReal.toReal_ofReal (mul_self_nonneg _),sq] using hg

def wallHilbert (m : ℕ) : Lp ℝ 2 Pstd :=
  if hl : 3 ≤ a+a then (wall_two ha hb m hl).toLp _ else 0

theorem wall_rep (m : ℕ) (hl : 3 ≤ a+a) : ⇑(wallHilbert ha hb m) =ᵐ[Pstd] wallValue ha hb m := by
  rw [wallHilbert,dif_pos hl]
  exact (wall_two ha hb m hl).coeFn_toLp

theorem wall_inner (m : ℕ) (hl : 3 ≤ a+a) (hr : 3 ≤ b+b) :
    ⟪wallHilbert ha hb m,wallHilbert hc hd m⟫_ℝ = (gram m a b).toReal := by
  rw [L2.inner_def,gram_eq ha hb hc hd,← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (wallValue_pos ha hb m x) (wallValue_pos hc hd m x))
    ((wallValue_meas ha hb m).mul (wallValue_meas hc hd m)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [wall_rep ha hb m hl,wall_rep hc hd m hr] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply,mul_comm]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCriterion -/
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
local instance bCountPalmCrossCriterion : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCriterion : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCriterion : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCriterion : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

open scoped InnerProductSpace

def gramLimit (a : ℕ → ℝ) (m : ℕ) :=
  ∃ C : ℝ, Tendsto (fun p : ℕ × ℕ => (gram m (a p.1) (a p.2)).toReal) atTop (𝓝 C)

theorem hilbert_criterion (m : ℕ) (ht : Tendsto a atTop (𝓝 2)) :
    gramLimit a m ↔ ∃ X : Lp ℝ 2 Pstd, Tendsto (fun n => wallHilbert (ha n) (hb n) m) atTop (𝓝 X) := by
  let X := fun n => wallHilbert (ha n) (hb n) m
  have hl : ∀ᶠ i in atTop, 3 ≤ a i + a i := (ht.add ht).eventually (le_mem_nhds (by norm_num))
  have he : (fun p : ℕ × ℕ => (gram m (a p.1) (a p.2)).toReal) =ᶠ[atTop]
      (fun p => ⟪X p.1,X p.2⟫_ℝ) := by
    rw [← prod_atTop_atTop_eq]
    filter_upwards [tendsto_fst.eventually hl,tendsto_snd.eventually hl] with p hp hq
    exact (wall_inner _ _ _ _ m hp hq).symm
  constructor
  · rintro ⟨C,hc⟩
    have h := hc.congr' he
    rw [← prod_atTop_atTop_eq] at h
    apply cauchySeq_tendsto_of_complete
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    have hs : Tendsto (fun p : ℕ × ℕ => ‖X p.1 - X p.2‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
      simp_rw [← real_inner_self_eq_norm_sq,inner_sub_sub_self]
      have hh := (((h.comp (tendsto_fst.prodMk tendsto_fst)).sub h).sub
        (h.comp (tendsto_snd.prodMk tendsto_fst))).add (h.comp (tendsto_snd.prodMk tendsto_snd))
      simpa only [Function.comp_def,sub_self,zero_sub,neg_add_cancel] using hh
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  · rintro ⟨Y,hY⟩
    refine ⟨⟪Y,Y⟫_ℝ, Tendsto.congr' he.symm ?_⟩
    rw [← prod_atTop_atTop_eq]
    exact (hY.comp tendsto_fst).inner (𝕜 := ℝ) (hY.comp tendsto_snd)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossGlue -/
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
local instance bCountPalmCrossGlue : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossGlue : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossGlue : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossGlue : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem wall_prob (m : ℕ) (ht : Tendsto a atTop (𝓝 2)) {X : Lp ℝ 2 Pstd}
    (h : Tendsto (fun n => wallHilbert (ha n) (hb n) m) atTop (𝓝 X)) :
    TendstoInMeasure Pstd (fun n => wallValue (ha n) (hb n) m) atTop X := by
  apply (tendstoInMeasure_of_tendsto_Lp h).congr' _ EventuallyEq.rfl
  filter_upwards [(ht.add ht).eventually (le_mem_nhds (by norm_num : (3:ℝ) < 2+2))] with i hi
  exact wall_rep _ _ _ hi

def whole (X : ℕ → Lp ℝ 2 Pstd) (x : Ω) := limUnder atTop (fun m => X m x)

theorem wall_glue (ht : Tendsto a atTop (𝓝 2)) {X : ℕ → Lp ℝ 2 Pstd}
    (h : ∀ m, Tendsto (fun n => wallHilbert (ha n) (hb n) m) atTop (𝓝 (X m))) :
    CriticalLength.InProbability Pstd (totals ha hb) (whole X) := by
  intro u hu
  obtain ⟨v,hv,he⟩ := simultaneous
    (F := fun m i => wallValue (ha (u i)) (hb (u i)) m) (Y := fun m => ⇑(X m))
    (fun m => (wall_prob ha hb m ht (h m)).comp hu.tendsto_atTop)
  refine ⟨v,hv,?_⟩
  filter_upwards [he,confined_full] with x hx hf
  obtain ⟨k,hk⟩ := hf
  have hl (m : ℕ) (hm : k ≤ m) :
      Tendsto (fun i => totals ha hb (u (v i)) x) atTop (𝓝 (X m x)) := by
    apply (hx m).congr'
    filter_upwards with i
    rw [wallValue,hk _ (Nat.cast_le.mpr hm)]
    rfl
  have he' : (fun m => X m x) =ᶠ[atTop] fun _ => X k x := by
    filter_upwards [eventually_ge_atTop k] with m hm
    exact tendsto_nhds_unique (hl m hm) (hl k le_rfl)
  rw [whole,(tendsto_const_nhds.congr' he'.symm).limUnder_eq]
  exact hl k le_rfl

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossMean -/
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
local instance bCountPalmCrossMean : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossMean : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossMean : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossMean : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

open scoped InnerProductSpace

theorem whole_meas (X : ℕ → Lp ℝ 2 Pstd) : Measurable (whole X) :=
  (StronglyMeasurable.limUnder (fun m => Lp.stronglyMeasurable (X m))).measurable

theorem mean_pairing (X : Lp ℝ 2 Pstd) :
    ⟪X,(memLp_const (μ := Pstd) (p := 2) (1 : ℝ)).toLp _⟫_ℝ = ∫ x, X x ∂Pstd := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := Pstd) (p := 2) (1 : ℝ)).coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply]

theorem mean_wall {b : ℝ} (hp : 0 < b) (hs : b < 2) (hl : 3 ≤ b+b) :
    1/4 ≤ ∫ x, wallHilbert hp hs 5 x ∂Pstd := by
  rw [integral_congr_ae (wall_rep hp hs 5 hl),integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (wallValue_pos hp hs 5)) (wallValue_meas hp hs 5).aestronglyMeasurable]
  have hf := (lintegral_ofReal_ne_top_iff_integrable
    (wallValue_meas hp hs 5).aestronglyMeasurable (ae_of_all _ (wallValue_pos hp hs 5))).mpr
    ((wall_two hp hs 5 hl).integrable (by norm_num))
  rw [← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)]
  apply ENNReal.toReal_mono hf
  simp only [wallValue,ENNReal.ofReal_toReal (measure_ne_top _ _),Nat.cast_ofNat]
  exact confined_scaled hp hs (by linarith)

theorem mean_limit (ht : Tendsto a atTop (𝓝 2)) {X : Lp ℝ 2 Pstd}
    (h : Tendsto (fun n => wallHilbert (ha n) (hb n) 5) atTop (𝓝 X)) :
    1/4 ≤ ∫ x, X x ∂Pstd := by
  rw [← mean_pairing]
  refine ge_of_tendsto (h.inner (𝕜 := ℝ) tendsto_const_nhds) ?_
  filter_upwards [(ht.add ht).eventually (le_mem_nhds (by norm_num : (3:ℝ) < 2+2))] with i hi
  rw [mean_pairing]
  exact mean_wall _ _ hi

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossPositive -/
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
local instance bCountPalmCrossPositive : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossPositive : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossPositive : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossPositive : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem wall_le_total (m i : ℕ) (x : Ω) : wallValue (ha i) (hb i) m x ≤ totals ha hb i x :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

theorem scalar_gram (ht : Tendsto a atTop (𝓝 2)) (hg : ∀ m, gramLimit a m) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ CriticalLength.InProbability Pstd (totals ha hb) Y ∧
      Pstd {x | Y x = 0} ≠ 1 ∧ ∀ᵐ x ∂Pstd, 0 < Y x := by
  choose X h using fun m => (hilbert_criterion ha hb m ht).mp (hg m)
  have hy := wall_glue ha hb ht h
  have hm := whole_meas X
  have hn : Pstd {x | whole X x = 0} ≠ 1 := by
    intro hz
    have hz' : ∀ᵐ x ∂Pstd, whole X x = 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hm measurable_const)).mpr hz
    obtain ⟨u,hu,he⟩ := hy id strictMono_id
    obtain ⟨v,hv,hv'⟩ := ((wall_prob ha hb 5 ht (h 5)).comp hu.tendsto_atTop).exists_seq_tendsto_ae
    have hh : ⇑(X 5) ≤ᵐ[Pstd] 0 := by
      filter_upwards [hz',he,hv'] with x hx hx' hx''
      rw [← show whole X x = (0 : Ω → ℝ) x from hx]
      exact le_of_tendsto_of_tendsto' hx'' (hx'.comp hv.tendsto_atTop)
        (fun i => wall_le_total ha hb 5 (u (v i)) x)
    exact (by norm_num : ¬ (1:ℝ)/4 ≤ 0)
      ((mean_limit ha hb ht (h 5)).trans (integral_nonpos_of_ae hh))
  exact ⟨whole X,hm,hy,hn,scalar_positive ha hb hy hn⟩

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTent -/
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
local instance bCountPalmCrossTent : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTent : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTent : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTent : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def tent (w : B) (r : ℝ) : B →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (1 - ‖z.val-w.val‖ / r).toNNReal, by fun_prop⟩

theorem tent_integral (μ : FiniteMeasure B) (w : B) {r : ℝ} (hr : 0 < r) :
    (μ : Measure B) {w} ≤ (∫⁻ z, tent w r z ∂(μ : Measure B)) ∧
    (∫⁻ z, tent w r z ∂(μ : Measure B)) ≤ (μ : Measure B) (cap w r) := by
  constructor
  · rw [← lintegral_indicator_one (measurableSet_singleton w)]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ ({w} : Set B)
    · rw [indicator_of_mem hz,Pi.one_apply,mem_singleton_iff.mp hz]
      change 1 ≤ ENNReal.ofReal (1 - ‖w.val-w.val‖ / r)
      simp
    rw [indicator_of_notMem hz]
    exact zero_le _
  · rw [← lintegral_indicator_one (cap_meas w r)]
    refine lintegral_mono fun z => ?_
    change ENNReal.ofReal (1 - ‖z.val-w.val‖ / r) ≤ _
    by_cases hz : z ∈ cap w r
    · rw [indicator_of_mem hz,Pi.one_apply]
      exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
    rw [indicator_of_notMem hz]
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr ((one_le_div hr).mpr (le_of_not_ge hz))) |>.le

theorem square_cap (μ : FiniteMeasure B) (w : B) (n : ℕ) :
    (μ : Measure B) (cap w (exp (-(n:ℝ))/2)) * (μ : Measure B) (cap w (exp (-(n:ℝ))/2)) ≤
    capPairs μ μ n := by
  rw [← Measure.prod_prod]
  apply measure_mono
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  change ‖u.val-w.val‖ ≤ _ at hu
  change ‖v.val-w.val‖ ≤ _ at hv
  change ‖v.val-u.val‖ ≤ _
  rw [norm_sub_rev] at hu
  linarith [norm_sub_le_norm_sub_add_norm_sub v.val w.val u.val]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossAtom -/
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
local instance bCountPalmCrossAtom : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossAtom : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossAtom : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossAtom : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem atom_test {μ : FiniteMeasure B} {ν : ℕ → FiniteMeasure B}
    (h : Tendsto ν atTop (𝓝 μ)) (w : B) (n : ℕ) :
    (μ : Measure B) {w} * (μ : Measure B) {w} ≤
      liminf (fun i => capPairs (ν i) (ν i) n) atTop := by
  have hp : 0 < exp (-(n:ℝ))/2 := by positivity
  have ht := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h (tent w (exp (-(n:ℝ))/2))
  have he := tent_integral μ w hp
  have hf := ne_top_of_le_ne_top (measure_ne_top _ _) he.2
  have hh := ENNReal.Tendsto.mul ht (Or.inr hf) ht (Or.inr hf)
  refine (mul_le_mul' he.1 he.1).trans (hh.liminf_eq.ge.trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards with i
  have hi := (tent_integral (ν i) w hp).2
  exact (mul_le_mul' hi hi).trans (square_cap _ w n)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossThin -/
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
local instance bCountPalmCrossThin : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossThin : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossThin : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossThin : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def shellGram (m N : ℕ) (a b : ℝ) :=
  (criticalScale a:ℝ≥0∞) * criticalScale b *
    ∫⁻ w, ∫⁻ z in cap w (exp (-(N:ℝ))), crossDensity a b m m (w,z) ∂mCircle ∂mCircle

def thinGram (a : ℕ → ℝ) (m : ℕ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ᶠ i in atTop, shellGram m N (a i) (a i) ≤ ε

theorem cap_gram {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)
    (m N : ℕ) :
    (∫⁻ x in underWall m, capPairs (scaledChaos ha hb x) (scaledChaos hc hd x) N ∂Pstd) ≤
      shellGram m N a b := by
  simp_rw [scaled_pair]
  rw [shellGram,← nearby_kernel ha hb hc hd,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by finiteness) (by finiteness))]
  exact mul_le_mul_of_nonneg_left (underWall_bound ha hb hc hd m N) (zero_le _)

theorem deep_gram (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ {a b : ℝ}, 0 < a → a < 2 → 0 < b → b < 2 →
      3 ≤ a+b → deepPair a b N → shellGram m N a b ≤ wallRate m N := by
  filter_upwards [nearby_bound m] with N hn a b ha hb hc hd hl he
  rw [shellGram,← nearby_kernel ha hb hc hd]
  refine (mul_le_mul_of_nonneg_left (hn ha hb hc hd le_rfl hl) (zero_le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (deep_residual m hb hd he) (zero_le _)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDiffuse -/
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
local instance bCountPalmCrossDiffuse : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDiffuse : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDiffuse : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDiffuse : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem diffuse_gram (hg : ∀ m, thinGram a m) {M : Ω → FiniteMeasure B}
    (hl : CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) M) :
    ∀ᵐ x ∂Pstd, NoAtoms (M x).toMeasure := by
  obtain ⟨v,hv,ht⟩ := hl id strictMono_id
  let U := fun i => scaledChaos (ha (v i)) (hb (v i))
  let f := fun n i x => capPairs (U i x) (U i x) n
  have hf (n i : ℕ) : Measurable (f n i) :=
    capPairs_meas (scaled_meas _ _) (scaled_meas _ _) n
  let g := fun x => ⨅ n, liminf (fun i => f n i x) atTop
  have hm : Measurable g := Measurable.iInf fun n => Measurable.liminf (hf n)
  have hh (m : ℕ) : ∀ᵐ x ∂Pstd, x ∈ underWall m → g x = 0 := by
    rw [← ae_restrict_iff' (underWall_meas m)]
    apply (lintegral_eq_zero_iff hm).mp
    by_contra hn
    obtain ⟨ε,hε,hb'⟩ := exists_between (pos_of_ne_zero hn)
    obtain ⟨n,hn'⟩ := hg m ε hε
    apply hb'.not_ge
    refine le_trans (b := ∫⁻ x in underWall m, liminf (fun i => f n i x) atTop ∂Pstd)
      (lintegral_mono fun x => iInf_le _ n) ((lintegral_liminf_le (hf n)).trans ?_)
    refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨i,hi,hj⟩ := (h.and (hv.tendsto_atTop.eventually hn')).exists
    exact hi.trans ((cap_gram (ha (v i)) (hb (v i)) (ha (v i)) (hb (v i)) m n).trans hj)
  filter_upwards [ht,ae_all_iff.mpr hh,confined_full] with x hx hg' hw
  obtain ⟨m,hm'⟩ := hw
  have hz := hg' m (fun k => by rw [hm' _ le_rfl];exact mem_univ _)
  constructor
  intro w
  have hs : (M x : Measure B) {w} * (M x : Measure B) {w} ≤ g x :=
    le_iInf fun n => atom_test (ν := fun i => U i x) hx w n
  rw [hz] at hs
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hs)).elim id id

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLength -/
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
local instance bCountPalmCrossLength : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLength : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLength : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLength : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem length_gram (ht : Tendsto a atTop (𝓝 2))
    (hg : ∀ m, gramLimit a m) (hd : ∀ m, thinGram a m) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) := by
  obtain ⟨Y,_,hy,_,hp⟩ := scalar_gram ha hb ht hg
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

theorem endpoint_gram (ht : Tendsto a atTop (𝓝 2))
    (hg : ∀ m, gramLimit a m) (hd : ∀ m, thinGram a m)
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
  obtain ⟨V,hv,hl,hm⟩ := length_gram ha hb ht hg hd
  exact ⟨V,hv,hl,hm,endpoint_of_limits ha hb ht A hv hm hl hc⟩

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
