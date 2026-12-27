import DiskDet.PalmJoinGateQuotient

/-! ## PalmJoinGateSum -/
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
local instance bCountPalmJoinGateSum : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGateSum : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGateSum : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGateSum : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def gateExpense (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) :=
  ∃ g : ℕ → ℝ, Summable g ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ k, ‖gateRate n w b e k d‖ ≤ g k

theorem gateRate_sum (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M)
    {e d : ℝ} (he : 0 < e) (hd : 0 < d) (hs : Summable fun k => gateRate n w b e k d) :
    (∑' k, gateRate n w b e k d) = (gateMass n w b e (-d)).toReal/d := by
  have h (v : ℝ) := (ENNReal.tendsto_toReal (gate_finite n w b e v)).comp
    (gateResidue_limit n w b e v)
  have ht := ((h (-d)).sub (h d)).div_const d
  rw [gate_zero n w hb he hd.le,ENNReal.toReal_zero,sub_zero] at ht
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (ht.congr' (Eventually.of_forall ?_))
  intro k
  simp only [gateRate,Finset.sum_range_sub (fun i => gateQuotient n w b e i d) k]
  have hz : gateQuotient n w b e 0 d = 0 := by simp [gateQuotient,gateResidue,alive]
  rw [hz,sub_zero]
  rfl

theorem gate_of_expense (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M)
    (h : ∀ᶠ e in 𝓝[>] (0:ℝ), gateExpense n w b e) : gateLimit n w b := by
  filter_upwards [h,self_mem_nhdsWithin] with e hex he
  obtain ⟨g,hg,hu⟩ := hex
  choose f hf using gateRate_limit n w b (show 0 < e from he)
  have ht := tendsto_tsum_of_dominated_convergence (f := fun d k => gateRate n w b e k d)
    hg hf hu
  refine ⟨_,ht.congr' ?_⟩
  filter_upwards [hu,self_mem_nhdsWithin] with d hd hp
  exact gateRate_sum n w hb he hp (Summable.of_norm_bounded hg hd)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinGateLength -/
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
local instance bCountPalmJoinGateLength : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinGateLength : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinGateLength : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinGateLength : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def rayExpenses :=
  ∀ (n : ℕ) (w : B) (b : ℕ → ℝ) (M : ℝ), (∀ i, |b i| ≤ M) →
    ∀ᶠ e in 𝓝[>] (0:ℝ), gateExpense n w b e

theorem wings_of_expenses (h : rayExpenses) (n : ℕ) {w z : B} (hne : w ≠ z)
    {a : ℕ → ℝ} (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2)) (L : ℝ) :
    wingConverges n w z a L := by
  apply wing_of_tail n hne hb ht
  refine ae_of_all _ fun u => ?_
  have hu := wing_bounded n hne L u
  have hv := fun i => (le_abs_self _).trans (hu i)
  exact tail_of_gate n w hv (gate_of_expense n w hv (h n w _ _ hu))

theorem off_of_expenses (h : rayExpenses) (m : ℕ) {a : ℕ → ℝ}
    (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2)) : offLimit m a := by
  apply off_of_wings m hb ht
  exact ae_of_all _ fun p hn => Eventually.of_forall fun n =>
    ⟨wings_of_expenses h n hn hb ht m,wings_of_expenses h n hn.symm hb ht m⟩

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem length_of_expenses (ht : Tendsto a atTop (𝓝 2))
    (h : rayExpenses) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) := by
  exact joined_length ha hb ht fun m => off_of_expenses h m hb ht
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitCov -/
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
local instance bCountPalmVisitCov : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitCov : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitCov : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitCov : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem partial_cap (w : B) (i j n : ℕ) :
    partialK n (pt i w) (pt j w) ≤ 2*n := by
  induction n with
  | zero => simp [partialK]
  | succ n ih =>
    rw [radial_step]
    have h := mul_le_one₀ (r_lt i).le (r_nonneg j) (r_lt j).le
    have hp : (radiusAt i * radiusAt j)^(n+1) ≤ 1 := pow_le_one₀ (mul_nonneg (r_nonneg i) (r_nonneg j)) h
    have hh := mul_le_one₀ hp (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹)
      (inv_le_one_of_one_le₀ (by simp))
    push_cast
    linarith

theorem high_bounds (n : ℕ) (w : B) {i j : ℕ} (h : i ≤ j) :
    2*(i:ℝ) - 2*n ≤ highCov n w i j ∧ highCov n w i j ≤ 2*(i:ℝ) + 4 := by
  unfold highCov
  constructor
  · exact sub_le_sub (ray_cov w h) (partial_cap w i j n)
  have hh := K_le_time j i w w
  rw [kernel_symm] at hh
  linarith [(radial_sandwich w i j n).1]

theorem high_diag (n : ℕ) (w : B) (i : ℕ) :
    0 ≤ highCov n w i i ∧ highCov n w i i ≤ 2*(i:ℝ) := by
  unfold highCov
  exact ⟨sub_nonneg.mpr (radial_sandwich w i i n).2,
    (sub_le_self _ (radial_sandwich w i i n).1).trans (pt_diag i w).le⟩

theorem highPath_meas (n : ℕ) (w : B) : Measurable (highPath n w) :=
  measurable_pi_lambda _ fun i => (highForm n _ (pt_lt (i+1) w)).meas

theorem highPath_tilt (n : ℕ) (w : B) (k : ℕ) (s : ℝ) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, HalfPlane.tilt s (highCov n w (k+1) (k+1)) (highPath n w x k) *
      f (highPath n w x) ∂Pstd) =
    ∫⁻ x, f (fun i => highPath n w x i + s * highCov n w (i+1) (k+1)) ∂Pstd :=
  form_tilt (fun i => highForm n _ (pt_lt (i+1) w))
    (fun i j => highCov n w (i+1) (j+1)) (fun _ _ => high_pairs n (pt_lt _ _) (pt_lt _ _)) k s hf
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitWindow -/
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
local instance bCountPalmVisitWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def corridor (H : ℝ) (k : ℕ) : Set Ω :=
  {y | -H < y k ∧ y k ≤ H + 2*slack (k+1) ∧ ∀ i < k, y i ≤ H}

theorem corridor_meas (H : ℝ) (k : ℕ) : MeasurableSet (corridor H k) := by
  simp only [corridor,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    ((measurableSet_le (measurable_pi_apply k) measurable_const).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply i) measurable_const))

def slot (A : Ensemble P Twig) (x : S) (i : ℕ) := A.val x (i,false)

def slotSet (k : ℕ) : Finset Twig := Finset.range (k+1) ×ˢ {false}

def slotWall (H t : ℝ) (k : ℕ) (j : Twig) := if j.1 = k then t else H

omit [IsProbabilityMeasure P] in
theorem slot_mem (A : Ensemble P Twig) (x : S) (H t : ℝ) (k : ℕ) :
    A.val x ∈ belowOn (slotSet k) (slotWall H t k) ↔
      slot A x k ≤ t ∧ ∀ i < k, slot A x i ≤ H := by
  constructor
  · intro h
    constructor
    · simpa [slotWall,slot] using h (k,false) (by simp [slotSet])
    intro i hi
    simpa [slotWall,slot,hi.ne] using h (i,false) (by simp [slotSet,hi.trans_le (Nat.le_succ k)])
  rintro ⟨ht,h⟩ ⟨i,r⟩ hi
  simp only [slotSet,Finset.mem_product,Finset.mem_range,Finset.mem_singleton] at hi
  obtain ⟨hi,rfl⟩ := hi
  by_cases hk : i = k
  · subst i
    simpa [slotWall,slot] using ht
  simpa [slotWall,slot,hk] using h i (by omega)

omit [IsProbabilityMeasure P] in
theorem corridor_diff (A : Ensemble P Twig) (H : ℝ) (k : ℕ) :
    slot A ⁻¹' corridor H k =
      (A.val ⁻¹' belowOn (slotSet k) (slotWall H (H+2*slack (k+1)) k)) \
      (A.val ⁻¹' belowOn (slotSet k) (slotWall H (-H) k)) := by
  ext x
  simp only [corridor,mem_preimage,mem_setOf_eq,mem_diff,slot_mem,lt_iff_not_ge]
  tauto

theorem corridor_measure (A : Ensemble P Twig) {H : ℝ} (hp : 0 ≤ H) (k : ℕ) :
    P (slot A ⁻¹' corridor H k) =
      P (A.val ⁻¹' belowOn (slotSet k) (slotWall H (H+2*slack (k+1)) k)) -
      P (A.val ⁻¹' belowOn (slotSet k) (slotWall H (-H) k)) := by
  rw [corridor_diff]
  refine measure_diff ?_ (A.meas (below_meas _ _)).nullMeasurableSet (measure_ne_top _ _)
  intro x hx
  obtain ⟨h,h'⟩ := (slot_mem A x H (-H) k).mp hx
  exact (slot_mem A x H _ k).mpr ⟨by linarith [slack_nonneg (k+1)],h'⟩

theorem corridor_law (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) (k : ℕ) :
    pairedLaw (slot ((lowRay n w).add (highRay n w)) ⁻¹' corridor H k) =
      Pstd (slot (pairRay w w) ⁻¹' corridor H k) := by
  let A := (lowRay n w).add (highRay n w)
  have h (i j : Twig) : A.cov i j = (pairRay w w).cov i j := by
    simp [A,lowRay,highRay,highCov,fromForms,Ensemble.add,pairRay,samples]
  have h' (b : Twig → ℝ) : pairedLaw (A.val ⁻¹' belowOn (slotSet k) b) =
      Pstd ((pairRay w w).val ⁻¹' belowOn (slotSet k) b) :=
    le_antisymm (finite_order A _ (fun i j => (h i j).le) (fun i => (h i i).symm) _ _)
      (finite_order _ A (fun i j => (h i j).ge) (fun i => h i i) _ _)
  change ((Pstd).prod Pstd) (slot A ⁻¹' corridor H k) = _
  rw [corridor_measure A hp,corridor_measure (pairRay w w) hp]
  exact congrArg₂ (· - ·) (h' _) (h' _)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitWalk -/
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
local instance bCountPalmVisitWalk : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitWalk : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitWalk : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitWalk : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem corridor_full (w : B) {H : ℝ} {m : ℕ} (hm : H ≤ m) (k : ℕ) :
    Pstd (slot (pairRay w w) ⁻¹' corridor H k) ≤ Pstd (walkTest w m (k+1)) + totalRate (k+1) := by
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl (radial_error w (k+1))))
  filter_upwards [regular_ae] with x hx
  intro hy
  by_cases h : x ∈ errorSet (radialError w (k+1)) (k+1)
  · exact Or.inr h
  have hs := slack_nonneg (k+1)
  have ha (j : ℕ) (hj : j ≤ k+1) :
      -(2*slack (k+1)) ≤ pathAt w x j - walk w (k+1) j x ∧
      pathAt w x j - walk w (k+1) j x ≤ 2*slack (k+1) :=
    abs_le.mp (outside_error h hj)
  change -H < pathAt w x (k+1) ∧ pathAt w x (k+1) ≤ H+2*slack (k+1) ∧
    ∀ i < k, pathAt w x (i+1) ≤ H at hy
  have hh (j : ℕ) (hj : j ≤ k+1) : walk w (k+1) j x ≤ ceilingAt m (k+1) := by
    unfold ceilingAt tolerance
    have ht := (ha j hj).1
    rcases j with _|j
    · have hf : pt 0 w = 0 := by simp [pt,radiusAt]
      have hz : pathAt w x 0 = 0 := by rw [pathAt,hf,obs_eq hx (by simp),field_zero]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    by_cases hh : j = k
    · subst j
      linarith [hy.2.1]
    linarith [hy.2.2 j (by omega)]
  refine Or.inl ⟨abs_le.mpr ⟨?_,hh _ le_rfl⟩,hh⟩
  unfold ceilingAt tolerance
  linarith [hy.1,(ha _ le_rfl).2]

theorem corridor_shift (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) (q k : ℕ) :
    Pstd {x | budget n x ≤ (q:ℝ)} * Pstd (highPath n w ⁻¹' corridor H k) ≤
      Pstd (slot (pairRay w w) ⁻¹' corridor (H+q) k) := by
  rw [← corridor_law n _ (by positivity),← Measure.prod_prod]
  apply measure_mono
  rintro ⟨u,x⟩ ⟨hu,hx⟩
  have h (i : ℕ) : - (q:ℝ) ≤ (lowForm n (pt (i+1) w)).val u ∧
      (lowForm n (pt (i+1) w)).val u ≤ q := abs_le.mp ((low_budget n (pt_lt (i+1) w) u).trans hu)
  change highPath n w x ∈ corridor H k at hx
  change (fun i => (lowForm n (pt (i+1) w)).val u + highPath n w x i) ∈ corridor (H+q) k
  exact ⟨by linarith [(h k).1,hx.1],by linarith [(h k).2,hx.2.1],fun i hi => by
    linarith [(h i).2,hx.2.2 i hi]⟩
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitJump -/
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
local instance bCountPalmVisitJump : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitJump : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitJump : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitJump : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem RayForm.mgf_le (X : RayForm) {t M : ℝ} (h : X.pairs X t) (ht : t ≤ 2*M) (hm : 0 ≤ M) :
    (∫⁻ x, ENNReal.ofReal (exp (X.val x)) ∂Pstd) ≤ ENNReal.ofReal (exp M) := by
  have he := read_law (v := X.coeff) (HasSum.congr_fun h (fun _ => sq _)) X.series
  have hh : mgf X.val Pstd 1 = exp ((t.toNNReal:ℝ)/2) := by
    simpa only [one_pow,one_mul,mul_one,zero_mul,zero_add] using mgf_gaussianReal he (t := 1)
  have hi : Integrable (fun x => exp (1 * X.val x)) Pstd := mgf_pos_iff.mp (hh.symm ▸ exp_pos _)
  simp only [one_mul] at hi
  simp only [mgf,one_mul] at hh
  have hl : (t.toNNReal:ℝ) ≤ 2*M := by rw [Real.coe_toNNReal']; exact max_le ht (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le),hh]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem RayForm.diff_sq (X Y : RayForm) {a b c : ℝ} (ha : X.pairs X a)
    (hb : Y.pairs Y b) (hc : Y.pairs X c) :
    (X.diff Y).pairs (X.diff Y) (a+b-2*c) := by
  have h := HasSum.sub (HasSum.add ha hb) (HasSum.mul_left 2 hc)
  exact h.congr_fun fun _ => by simp only [RayForm.diff]; ring

theorem high_jump (n : ℕ) (w : B) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (exp (stepRead k (highPath n w x))) ∂Pstd) ≤
      ENNReal.ofReal (exp (1+2*n)) := by
  have h (i j : ℕ) : (highForm n _ (pt_lt i w)).pairs (highForm n _ (pt_lt j w))
      (highCov n w i j) := high_pairs n _ _
  cases k with
  | zero =>
    simp only [stepRead,if_true,sub_zero]
    exact RayForm.mgf_le _ (h 1 1) ((high_diag n w 1).2.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  | succ k =>
    simp only [stepRead,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    let X := highForm n _ (pt_lt (k+2) w)
    let Y := highForm n _ (pt_lt (k+1) w)
    change (∫⁻ x, ENNReal.ofReal (exp ((X.diff Y).val x)) ∂Pstd) ≤ _
    have hv := RayForm.diff_sq X Y (h (k+2) (k+2)) (h (k+1) (k+1)) (h (k+1) (k+2))
    refine RayForm.mgf_le (X.diff Y) hv ?_ (by positivity)
    have ha := (high_diag n w (k+2)).2
    have hb := (high_diag n w (k+1)).2
    have hc := (high_bounds n w (Nat.le_succ (k+1))).1
    push_cast at *
    linarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitCost -/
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
local instance bCountPalmVisitCost : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitCost : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitCost : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitCost : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def visit (H : ℝ) (k : ℕ) := {y : Ω | -H < y k ∧ ∀ i < k, y i ≤ H}

theorem visit_meas (H : ℝ) (k : ℕ) : MeasurableSet (visit H k) := by
  simp only [visit,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply k)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply i) measurable_const)

def visitBill (H : ℝ) (k : ℕ) := (visit H k).indicator (fun y => ENNReal.ofReal (exp (|y k|/64)))
theorem bill_meas (H : ℝ) (k : ℕ) : Measurable (visitBill H k) :=
  Measurable.indicator (by fun_prop) (visit_meas _ _)

def visitCost (n : ℕ) (w : B) (H : ℝ) (k : ℕ) :=
  ∫⁻ x, visitBill H k (highPath n w x) ∂Pstd

theorem visit_estimate {H : ℝ} (hp : 0 ≤ H) {m : ℕ} (hm : H ≤ m) (k : ℕ) (y : Ω) :
    visitBill H k y ≤ ENNReal.ofReal (price m (k+1)) *
      ((corridor H k).indicator 1 y +
        ENNReal.ofReal (exp (-slack (k+1))) * ENNReal.ofReal (exp (stepRead k y))) := by
  unfold visitBill
  by_cases h : y ∈ visit H k
  · rw [indicator_of_mem h,mul_add]
    by_cases he : y k ≤ H+2*slack (k+1)
    · rw [indicator_of_mem (show y ∈ corridor H k from ⟨h.1,he,h.2⟩),Pi.one_apply,mul_one]
      have hb := (abs_le.mpr ⟨by linarith [h.1,slack_nonneg (k+1)],he⟩)
      unfold price
      exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))
    refine le_add_left ?_
    have ht : y k - stepRead k y ≤ H := by
      unfold stepRead
      split
      · linarith
      · linarith [h.2 (k-1) (by omega)]
    have hs := slack_nonneg (k+1)
    unfold price
    rw [abs_of_nonneg (by linarith : 0 ≤ y k),← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  rw [indicator_of_notMem h]
  exact zero_le _

theorem visit_cost_bound (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) {m : ℕ} (hm : H ≤ m) (k : ℕ) :
    visitCost n w H k ≤ ENNReal.ofReal (price m (k+1)) *
      (Pstd (highPath n w ⁻¹' corridor H k) +
        ENNReal.ofReal (exp (-slack (k+1))) * ENNReal.ofReal (exp (1+2*n))) := by
  have hf := highPath_meas n w (corridor_meas H k)
  have hi (x : Ω) : (corridor H k).indicator (1 : Ω → ℝ≥0∞) (highPath n w x) =
      (highPath n w ⁻¹' corridor H k).indicator 1 x := by
    by_cases h : highPath n w x ∈ corridor H k
    · rw [indicator_of_mem h,indicator_of_mem (mem_preimage.mpr h)];rfl
    rw [indicator_of_notMem h,indicator_of_notMem (mt mem_preimage.mp h)]
  refine (lintegral_mono (μ := Pstd) fun x => visit_estimate hp hm k (highPath n w x)).trans ?_
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_one.indicator hf),lintegral_indicator_one hf,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact high_jump n w k

theorem visit_fin (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) (k : ℕ) :
    visitCost n w H k ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) (visit_cost_bound n w hp (Nat.le_ceil H) k)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitSummable -/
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
local instance bCountPalmVisitSummable : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitSummable : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitSummable : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitSummable : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem corridor_estimate (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, Pstd (highPath n w ⁻¹' corridor H k) ≤
      ENNReal.ofReal (C * ((↑(k+1) : ℝ)^(-5/4:ℝ))) := by
  obtain ⟨q,hq⟩ := budget_band n
  obtain ⟨m,hm⟩ := exists_nat_ge (H+q)
  let A := Pstd {x | budget n x ≤ (q:ℝ)}
  have hA : 0 < A.toReal := ENNReal.toReal_pos hq (measure_ne_top _ _)
  have hc : 0 ≤ constantRate m := by unfold constantRate; positivity
  refine ⟨(constantRate m ^ 3 + 2*exp 13) / A.toReal,by positivity,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventual_cube m)] with k hk
  have he := (corridor_shift n w hp q k).trans
    ((corridor_full w hm k).trans (add_le_add (hk w) (error_strong _)))
  rw [envelope,← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (-5/12:ℝ) * (↑(3:ℕ):ℝ) = -5/4 by norm_num,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at he
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  rw [← ENNReal.ofReal_toReal (measure_ne_top Pstd (highPath n w ⁻¹' corridor H k))]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ hA]
  unfold A
  linarith [mul_le_mul_of_nonneg_left (slack_power (Nat.succ_pos k))
    (by positivity : 0 ≤ 2*exp 13)]

theorem visit_summable (n : ℕ) (w : B) {H : ℝ} (hp : 0 ≤ H) :
    Summable (fun k => (visitCost n w H k).toReal) := by
  obtain ⟨m,hm⟩ := exists_nat_ge H
  obtain ⟨C,hC,h⟩ := corridor_estimate n w hp
  let D := exp ((4*log 2 + m + 10)/64) * (C + exp (1+2*n))
  have hs : Summable (fun j : ℕ => D * (j:ℝ)^(-19/16:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat ((summable_nat_add_iff 1).mpr hs) ?_
  filter_upwards [h] with k hk
  have hk' := Nat.succ_pos k
  have he := (visit_cost_bound n w hp hm k).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (price_le m hk')) (add_le_add hk
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (slack_power hk')) le_rfl)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (↑(k+1:ℕ) : ℝ)^(-5/4:ℝ)),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at he
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine hh.trans (le_of_eq ?_)
  unfold D
  rw [show (-19/16:ℝ) = 1/16 + (-5/4) by norm_num,
    rpow_add (by positivity : (0:ℝ) < ↑(k+1:ℕ))]
  ring
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitPerturb -/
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
local instance bCountPalmVisitPerturb : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitPerturb : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitPerturb : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitPerturb : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def visitPath (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) (y : Ω) :=
  gatePath b e d (fun i => y i - d/2*highCov n w (i+1) (k+1))

theorem visitPath_meas (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :
    Measurable (visitPath n w b e k d) := by
  unfold visitPath gatePath
  fun_prop

theorem visitPath_error (n : ℕ) (w : B) (b : ℕ → ℝ) {e : ℝ} (he : 0 < e)
    {k i : ℕ} (hi : i ≤ k) (d : ℝ) (y : Ω) :
    |visitPath n w b e k d y i - gatePath b e 0 y i| ≤ ((n:ℝ)+2)*|d|/e := by
  have ht := high_bounds n w (Nat.succ_le_succ hi)
  have hh : |(↑(i+1):ℝ) - highCov n w (i+1) (k+1)/2| ≤ (n:ℝ)+2 := by
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith⟩
  rw [show visitPath n w b e k d y i - gatePath b e 0 y i =
    ((↑(i+1):ℝ) - highCov n w (i+1) (k+1)/2)*d/e by unfold visitPath gatePath;ring,
    abs_div,abs_mul,abs_of_pos he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) he.le

theorem visitPath_loss (n : ℕ) (w : B) (b : ℕ → ℝ) {e : ℝ} (he : 0 < e)
    (k : ℕ) (d : ℝ) (y : Ω) :
    loss 0 k (visitPath n w b e k d y) ≤ loss 0 k (visitPath n w b e k (-d) y) +
      (4*((n:ℝ)+2)/e)*|d| := by
  let t := ((n:ℝ)+2)*|d|/e
  let Y := visitPath n w b e k d y
  let Z := visitPath n w b e k (-d) y
  have h (i : ℕ) (hi : i ≤ k) : Z i ≤ Y i + 2*t ∧ Y i ≤ Z i + 2*t := by
    have ha := abs_le.mp (visitPath_error n w b he hi d y)
    have hb := abs_le.mp (visitPath_error n w b he hi (-d) y)
    rw [abs_neg] at hb
    unfold Y Z t
    constructor <;> linarith
  have ht : 0 ≤ 2*t := by unfold t;positivity
  have hl : alive 0 Y k ≤ alive 0 Z k + 2*t :=
    alive_compare ht 0 k fun i hi => (h i hi.le).1
  have hr : alive 0 Z (k+1) ≤ alive 0 Y (k+1) + 2*t :=
    alive_compare ht 0 (k+1) fun i hi => (h i (Nat.le_of_lt_succ hi)).2
  rw [show 4*((n:ℝ)+2)/e*|d| = 4*t by unfold t;ring,loss,loss]
  change alive 0 Y k - alive 0 Y (k+1) ≤ alive 0 Z k - alive 0 Z (k+1) + 4*t
  linarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitTilt -/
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
local instance bCountPalmVisitTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitTilt : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitTilt : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def visitLevel (n : ℕ) (M e : ℝ) := M+e+(n:ℝ)+2

theorem visit_support (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) (k : ℕ) {d : ℝ} (hd : |d| ≤ 1/64) (y : Ω)
    (h : 0 < loss 0 k (visitPath n w b e k d y)) :
    y ∈ visit (visitLevel n M e) k := by
  obtain ⟨hp,hk⟩ := loss_start h
  have hv : ((n:ℝ)+2)*|d| ≤ (n:ℝ)+2 :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  have hu (i : ℕ) (hi : i ≤ k) :
      |visitPath n w b e k d y i - (fence 0 i + (y i - b i)/e)| ≤ ((n:ℝ)+2)/e := by
    simpa only [gatePath,zero_mul,add_zero] using
      (visitPath_error n w b he hi d y).trans (div_le_div_of_nonneg_right hv he.le)
  unfold visitLevel
  constructor
  · have ha : -((n:ℝ)+2)/e < (y k - b k)/e := by
      rw [neg_div]
      linarith [(abs_le.mp (hu k le_rfl)).2]
    linarith [(div_lt_div_iff_of_pos_right he).mp ha,(abs_le.mp (hb k)).1]
  intro i hi
  have ha : (y i - b i)/e ≤ (e+((n:ℝ)+2))/e := by
    rw [add_div,div_self he.ne']
    linarith [(abs_le.mp (hu i hi.le)).1,alive_below hp hi]
  linarith [(div_le_div_iff_of_pos_right he).mp ha,(abs_le.mp (hb i)).2]

theorem visit_tilt_gap {d y v s t C : ℝ} (hd : |d| ≤ 1/64) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ C) (hst : s ≤ t + C*|d|) :
    exp (d/2*y - (d/2)^2*v/2)*s ≤ exp (-d/2*y - (-d/2)^2*v/2)*t +
      ((128+C)*|d|)*exp (|y|/64) := by
  let a := d/2*y - (d/2)^2*v/2
  have he : -d/2*y - (-d/2)^2*v/2 = -d*y+a := by unfold a;ring
  have hh : s ≤ exp (-d*y)*t + |d| * (|y|+C) := by
    have hy : d*y ≤ |d| * |y| := by rw [← abs_mul];exact le_abs_self _
    have hz := mul_le_mul_of_nonneg_right (add_one_le_exp (-d*y)) ht
    linarith [mul_le_mul_of_nonneg_right hy ht,mul_le_mul_of_nonneg_left ht'
      (mul_nonneg (abs_nonneg d) (abs_nonneg y))]
  have hb : exp a * (|y|+C) ≤ (128+C) * exp (|y|/64) := by
    have ha : a ≤ |y|/128 := by
      have hy : d*y ≤ |d| * |y| := by rw [← abs_mul]; exact le_abs_self _
      unfold a
      linarith [mul_nonneg (sq_nonneg (d/2)) hv,mul_le_mul_of_nonneg_right hd (abs_nonneg y)]
    have h₁ : |y|+C ≤ (128+C)*exp (|y|/128) := by
      linarith [add_one_le_exp (|y|/128),
        mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (by positivity : 0 ≤ |y|/128)) hc]
    calc
      _ ≤ exp (|y|/128) * ((128+C) * exp (|y|/128)) := by gcongr
      _ = _ := by rw [mul_left_comm,← exp_add];ring_nf
  rw [he,exp_add]
  change exp a * s ≤ _
  linarith [mul_le_mul_of_nonneg_left hh (exp_pos a).le,
    mul_le_mul_of_nonneg_left hb (abs_nonneg d)]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitLoss -/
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
local instance bCountPalmVisitLoss : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitLoss : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitLoss : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitLoss : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def visitFactor (n : ℕ) (e : ℝ) := 128 + 4*((n:ℝ)+2)/e

theorem visitFactor_pos (n : ℕ) {e : ℝ} (he : 0 < e) : 0 < visitFactor n e := by
  unfold visitFactor
  positivity

theorem tilt_visit (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) (k : ℕ) {d : ℝ} (hd : |d| ≤ 1/64) (y : Ω) :
    HalfPlane.tilt (d/2) (highCov n w (k+1) (k+1)) (y k) * paid 0 k (visitPath n w b e k d y) ≤
    HalfPlane.tilt (-d/2) (highCov n w (k+1) (k+1)) (y k) * paid 0 k (visitPath n w b e k (-d) y) +
      ENNReal.ofReal (visitFactor n e * |d|) * visitBill (visitLevel n M e) k y := by
  by_cases h : 0 < loss 0 k (visitPath n w b e k d y)
  · have hw := visit_support n w hb he k hd y h
    have hl : loss 0 k (visitPath n w b e k (-d) y) ≤ 1 :=
      (sub_le_self _ (alive_pos _ _ _)).trans (alive_le _ _ _)
    have hp := visitFactor_pos n he
    unfold HalfPlane.tilt paid visitBill
    rw [indicator_of_mem hw,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (loss_pos _ _ _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (visit_tilt_gap hd (high_diag n w (k+1)).1
      (loss_pos _ _ _) hl (by positivity) (visitPath_loss n w b he k d y))
  rw [paid,ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]
  exact zero_le _

def visitFlux (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :=
  ∫⁻ x, paid 0 k (gatePath b e d (highPath n w x)) ∂Pstd

theorem visitFlux_eq (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :
    visitFlux n w b e k d =
      ∫⁻ x, HalfPlane.tilt (d/2) (highCov n w (k+1) (k+1)) (highPath n w x k) *
        paid 0 k (visitPath n w b e k d (highPath n w x)) ∂Pstd := by
  have hm := (loss_meas 0 k).ennreal_ofReal.comp (visitPath_meas n w b e k d)
  refine Eq.trans ?_ (highPath_tilt n w k (d/2) hm).symm
  apply lintegral_congr
  intro x
  simp [visitPath,paid]
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitFlux -/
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
local instance bCountPalmVisitFlux : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitFlux : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitFlux : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitFlux : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem visitFlux_compare (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) (k : ℕ) {d : ℝ} (hd : |d| ≤ 1/64) :
    visitFlux n w b e k d ≤ visitFlux n w b e k (-d) +
      ENNReal.ofReal (visitFactor n e * |d|) * visitCost n w (visitLevel n M e) k := by
  rw [visitFlux_eq,visitFlux_eq n w b e k (-d),visitCost,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable (fun x => ENNReal.ofReal (visitFactor n e * |d|) *
      visitBill (visitLevel n M e) k (highPath n w x)) :=
    measurable_const.mul ((bill_meas _ _).comp (highPath_meas n w))
  rw [← lintegral_add_right _ hm]
  exact lintegral_mono (fun x => tilt_visit n w hb he k hd _)

theorem gate_split (n : ℕ) (w : B) (b : ℕ → ℝ) (e d : ℝ) (k : ℕ) :
    gateResidue n w b e d k = gateResidue n w b e d (k+1) + visitFlux n w b e k d := by
  unfold gateResidue visitFlux
  rw [← lintegral_add_left (gate_read n w b e d (k+1)).ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [paid,← ENNReal.ofReal_add (alive_pos _ _ _) (loss_pos _ _ _),loss,add_sub_cancel]

theorem visitFlux_fin (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :
    visitFlux n w b e k d ≠ ∞ := by
  have hh : gateResidue n w b e d k ≠ ∞ :=
    ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd) ≠ ∞ by simp)
      (lintegral_mono fun _ => ENNReal.ofReal_le_one.mpr (alive_le _ _ _))
  rw [gate_split] at hh
  exact (ENNReal.add_ne_top.mp hh).2

theorem gateRate_eq (n : ℕ) (w : B) (b : ℕ → ℝ) (e : ℝ) (k : ℕ) (d : ℝ) :
    gateRate n w b e k d =
    ((visitFlux n w b e k d).toReal - (visitFlux n w b e k (-d)).toReal) / d := by
  have h (t : ℝ) : gateResidue n w b e t (k+1) ≠ ∞ :=
    ne_top_of_le_ne_top (show (∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd) ≠ ∞ by simp)
      (lintegral_mono fun _ => ENNReal.ofReal_le_one.mpr (alive_le _ _ _))
  unfold gateRate gateQuotient
  rw [gate_split n w b e (-d) k,gate_split n w b e d k,
    ENNReal.toReal_add (h _) (visitFlux_fin _ _ _ _ _ _),
    ENNReal.toReal_add (h _) (visitFlux_fin _ _ _ _ _ _)]
  ring

theorem visitLevel_nonneg (n : ℕ) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) : 0 ≤ visitLevel n M e := by
  have hh := (abs_nonneg _).trans (hb 0)
  unfold visitLevel
  positivity

theorem visitFlux_real (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) (k : ℕ) {d : ℝ} (hd : |d| ≤ 1/64) :
    (visitFlux n w b e k d).toReal ≤ (visitFlux n w b e k (-d)).toReal +
      (visitFactor n e * |d|) * (visitCost n w (visitLevel n M e) k).toReal := by
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := visitFactor n e * |d|))
    (visit_fin n w (visitLevel_nonneg n hb he) k)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨visitFlux_fin _ _ _ _ _ _,hf⟩)
    (visitFlux_compare n w hb he k hd)
  have hp := visitFactor_pos n he
  rwa [ENNReal.toReal_add (visitFlux_fin _ _ _ _ _ _) hf,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hh
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
