import DiskDet.PalmCrossDecode

/-! ## PalmCrossPath -/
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
local instance bCountPalmCrossPath : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossPath : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossPath : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossPath : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def crossPath (a b : ℝ) (w z u : B) (x : Ω) (j : ℕ) :=
  pathAt u x j + b/2*K (pt j u) (ray 1 z) + a/2*K (pt j u) (ray 1 w)

theorem cont_K (i : ℕ) (w : B) : Continuous (fun u => K (pt i u) (ray 1 w)) := by
  have hne (u : B) : ‖1 - pt i u * conj (ray 1 w)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro e
    have hh := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_conj,ray,radial_norm zero_le_one,mul_one] at hh
    exact (pt_lt i u).ne hh.symm
  unfold K
  refine continuous_const.mul (Continuous.log ?_ hne)
  unfold pt
  fun_prop

theorem readPath_shift {x : Ω} (hx : x ∉ exceptional) (a b : ℝ) (w z u : B) :
    readPath (inserted a w (inserted b z (observe x))) u = crossPath a b w z u x := by
  funext i
  have hf : Continuous (fun v => crossPath a b w z v x i) :=
    ((DiskDet.TripleAction.rays.cont_obs hx i).add (continuous_const.mul (cont_K i z))).add
      (continuous_const.mul (cont_K i w))
  apply readPath_eq _ _ _ hf
  intro k
  simp only [inserted,addRoot,observe,rays,allRays,Nat.unpair_pair,crossPath,pathAt]

def crossEvent (a b L J : ℝ) (w z : B) :=
  {x | crossPath a b w z w x ∈ lineSafe L 2 ∧ crossPath a b w z z x ∈ lineSafe J 2}

theorem crossEvent_meas (a b L J : ℝ) (w z : B) : MeasurableSet (crossEvent a b L J w z) := by
  have h (u : B) : Measurable (crossPath a b w z u) :=
    measurable_pi_lambda _ fun _ => ((obs_meas _).add_const _).add_const _
  exact (h w (safe_meas _ _)).inter (h z (safe_meas _ _))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTest -/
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
local instance bCountPalmCrossTest : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTest : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTest : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTest : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


local notation "D2" => ((B × Ω) × B)

def keepPair (L J : ℝ) : Set D2 :=
  {p | readPath p.1.2 p.1.1 ∈ lineSafe L 2 ∧ readPath p.1.2 p.2 ∈ lineSafe J 2}

theorem keepPair_meas (L J : ℝ) : MeasurableSet (keepPair L J) := by
  have hu : Measurable (fun p : D2 => readPath p.1.2 p.1.1) :=
    readPath_meas.comp (show Measurable (fun p : D2 => (p.1.2,p.1.1)) by fun_prop)
  have hv : Measurable (fun p : D2 => readPath p.1.2 p.2) :=
    readPath_meas.comp (show Measurable (fun p : D2 => (p.1.2,p.2)) by fun_prop)
  exact (hu (safe_meas _ _)).inter (hv (safe_meas _ _))

def testPair (L J : ℝ) (G : B × B → ℝ≥0∞) :=
  (keepPair L J).indicator (fun p => G (p.1.1,p.2))

theorem testPair_meas (L J : ℝ) {G : B × B → ℝ≥0∞} (hg : Measurable G) :
    Measurable (testPair L J G) :=
  (hg.comp (show Measurable (fun p : D2 => (p.1.1,p.2)) by fun_prop)).indicator (keepPair_meas L J)

theorem testPair_at {x : Ω} (hx : x ∉ exceptional) (L J : ℝ) (G : B × B → ℝ≥0∞)
    (μ ν : Measure B) :
    (∫⁻ w, ∫⁻ z, testPair L J G ((w,observe x),z) ∂ν ∂μ) =
      ∫⁻ w in confined L x, ∫⁻ z in confined J x, G (w,z) ∂ν ∂μ := by
  rw [← lintegral_indicator (confined_meas L x)]
  refine lintegral_congr fun w => ?_
  by_cases h : w ∈ confined L x
  · rw [indicator_of_mem h,← lintegral_indicator (confined_meas J x)]
    refine lintegral_congr fun z => ?_
    have he : ((w,observe x),z) ∈ keepPair L J ↔ z ∈ confined J x := by
      simp only [keepPair,mem_setOf_eq,readPath_sample hx]
      exact and_iff_right h
    by_cases hz : z ∈ confined J x
    · rw [testPair,indicator_of_mem (he.mpr hz),indicator_of_mem hz]
    rw [testPair,indicator_of_notMem (mt he.mp hz),indicator_of_notMem hz]
  rw [indicator_of_notMem h,← lintegral_zero (μ := ν)]
  refine lintegral_congr fun z => ?_
  apply indicator_of_notMem
  intro he
  apply h
  change pathAt w x ∈ lineSafe L 2
  rw [← show readPath (observe x) w = pathAt w x from readPath_sample hx w]
  exact he.1

theorem testPair_shift (a b L J : ℝ) (G : B × B → ℝ≥0∞) (w z : B) :
    (∫⁻ x, testPair L J G ((w,inserted a w (inserted b z (observe x))),z) ∂Pstd) =
      G (w,z) * Pstd (crossEvent a b L J w z) := by
  rw [← setLIntegral_const,← lintegral_indicator (crossEvent_meas _ _ _ _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [regular_ae] with x hx
  have he : ((w,inserted a w (inserted b z (observe x))),z) ∈ keepPair L J ↔
      x ∈ crossEvent a b L J w z := by
    simp only [keepPair,crossEvent,mem_setOf_eq,readPath_shift hx]
  by_cases h : x ∈ crossEvent a b L J w z
  · rw [testPair,indicator_of_mem (he.mpr h),indicator_of_mem h]
  rw [testPair,indicator_of_notMem (mt he.mp h),indicator_of_notMem h]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossWindow -/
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
local instance bCountPalmCrossWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def initialWindow (m n : ℕ) := {y : Ω | -2*slack n ≤ y n ∧ ∀ j ≤ n, y j ≤ m+4}

theorem window_meas (m n : ℕ) : MeasurableSet (initialWindow m n) := by
  have hh : MeasurableSet {y : Ω | ∀ j ≤ n, y j ≤ m+4} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) measurable_const
  exact (measurableSet_le measurable_const (measurable_pi_apply n)).inter hh

theorem window_prob (u : B) (m n : ℕ) :
    Pstd (pathAt u ⁻¹' initialWindow m n) ≤ Pstd (walkTest u m n) + totalRate n := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl (radial_error u n)))
  intro x hx
  by_cases h : x ∈ errorSet (radialError u n) n
  · exact Or.inr h
  have hs := slack_nonneg n
  have hh (j : ℕ) (hj : j ≤ n) := abs_le.mp (outside_error h hj)
  simp only [radialError,tolerance] at hh
  change -2*slack n ≤ obs (pt n u) x ∧ ∀ j ≤ n, obs (pt j u) x ≤ m+4 at hx
  refine Or.inl ⟨?_,fun j hj => ?_⟩
  · unfold ceilingAt tolerance
    exact abs_le.mpr ⟨by linarith [hh n le_rfl,Nat.cast_nonneg (α := ℝ) m],
      by linarith [hh n le_rfl,hx.2 n le_rfl]⟩
  unfold ceilingAt tolerance
  linarith [hh j hj,hx.2 j hj]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossKernel -/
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
local instance bCountPalmCrossKernel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossKernel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossKernel : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossKernel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)


def crossDensity (a b L J : ℝ) (p : B × B) :=
  factor (√(a*b)) p.1 p.2 * Pstd (crossEvent a b L J p.1 p.2)

theorem confined_kernel (L J : ℝ) {G : B × B → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ x, ∫⁻ w in confined L x, ∫⁻ z in confined J x, G (w,z)
      ∂(sub_limit hc hd x : Measure B) ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ w, ∫⁻ z, G (w,z) * crossDensity a b L J (w,z) ∂mCircle ∂mCircle := by
  refine Eq.trans ?_ ((cross_pair ha hb hc hd (testPair_meas L J hg)).trans ?_)
  · exact lintegral_congr_ae (regular_ae.mono fun x hx => (testPair_at hx L J G _ _).symm)
  refine lintegral_congr fun w => lintegral_congr fun z => ?_
  rw [testPair_shift,crossDensity,mul_left_comm]

def trapped {a : ℝ} (ha : 0 < a) (hb : a < 2) (L : ℝ) (x : Ω) :=
  (sub_limit ha hb x : Measure B) (confined L x)

theorem trapped_meas (L : ℝ) : Measurable (trapped ha hb L) := by
  have h := root_int_meas (sub_measurable_limit ha hb)
    ((show Measurable (1 : Ω × B → ℝ≥0∞) from measurable_one).indicator (confined_joint L))
  have he (x : Ω) : trapped ha hb L x = ∫⁻ z, {p : Ω × B | p.2 ∈ confined L p.1}.indicator
      (1 : Ω × B → ℝ≥0∞) (x,z) ∂(sub_limit ha hb x : Measure B) :=
    (lintegral_indicator_one (confined_meas L x)).symm
  exact (funext he).symm ▸ h

theorem trapped_moment (L J : ℝ) :
    (∫⁻ x, trapped ha hb L x * trapped hc hd J x ∂Pstd) =
      ∫⁻ w, ∫⁻ z, crossDensity a b L J (w,z) ∂mCircle ∂mCircle := by
  simpa only [Pi.one_apply,setLIntegral_const,one_mul,trapped,mul_comm] using
    confined_kernel ha hb hc hd L J (G := 1) measurable_one

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossPrefix -/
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
local instance bCountPalmCrossPrefix : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossPrefix : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossPrefix : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossPrefix : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem at_distance {n : ℕ} {w z : B} (h : ‖z.val-w.val‖ ≤ exp (-(n:ℝ)))
    {j : ℕ} (hj : j ≤ n) : 2*j-4 ≤ K (pt j w) (ray 1 z) := by
  have ht := (ray_cont w z j).tendsto.comp radius_limit
  apply ge_of_tendsto ht
  filter_upwards [radius_limit.eventually (le_mem_nhds
    (show 1-exp (-(j:ℝ)) < 1 by linarith [exp_pos (-(j:ℝ))]))] with i hi
  have h' : ‖w.val-z.val‖ ≤ exp (-(j:ℝ)) := by
    rw [norm_sub_rev]
    exact h.trans (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hj)))
  rw [Function.comp_apply,kernel_symm]
  exact coarse_cov ⟨r_nonneg i,r_lt i⟩ j z w (by linarith) h'

def linePrefix (n : ℕ) (h d : ℝ) := {y : Ω | ∀ i ≤ n, y i + d*i ≤ h}

theorem prefix_meas (n : ℕ) (h d : ℝ) : MeasurableSet (linePrefix n h d) := by
  simp only [linePrefix,setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply i).add_const _) measurable_const

theorem cross_prefix {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 2)
    {m n : ℕ} (hm : L ≤ m) (J : ℝ) {w z : B}
    (h : ‖z.val-w.val‖ ≤ exp (-(n:ℝ))) :
    crossEvent a b L J w z ⊆ pathAt w ⁻¹' linePrefix n (m+4) (a+b-2) := by
  intro x hx i hi
  have he := hx.1 i
  unfold crossPath at he
  nlinarith [mul_le_mul_of_nonneg_left (at_distance h hi) hb,
    mul_le_mul_of_nonneg_left (root_lower i w) ha]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTilt -/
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
local instance bCountPalmCrossTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTilt : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTilt : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def liftedLine (w : B) (n m : ℕ) (d : ℝ) (y : Ω) :=
  (linePrefix n (m+4) d).indicator (1 : Ω → ℝ≥0∞)
    (fun j => y j - d/2*K (pt j w) (pt n w))

theorem liftedLine_meas (w : B) (n m : ℕ) (d : ℝ) : Measurable (liftedLine w n m d) :=
  (measurable_one.indicator (prefix_meas n ((m:ℝ)+4) d)).comp
    (measurable_pi_lambda _ fun j => (measurable_pi_apply j).sub_const _)

theorem prefix_law (w : B) (n m : ℕ) (d : ℝ) :
    Pstd (pathAt w ⁻¹' linePrefix n (m+4) d) =
    ∫⁻ x, bias d (pt n w) x * liftedLine w n m d (pathAt w x) ∂Pstd := by
  have h := tilt_test (fun j => pt j w) (fun _ => pt_lt _ _) (pt_lt n w) d
    (liftedLine_meas w n m d)
  refine Eq.trans ?_ h.symm
  have hm : Measurable (pathAt w) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [← lintegral_indicator_one (hm (prefix_meas _ _ _))]
  apply lintegral_congr
  intro x
  simp only [liftedLine,add_sub_cancel_right]
  rfl

theorem lifted_bound (w : B) (n m : ℕ) {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) (x : Ω) :
    bias d (pt n w) x * liftedLine w n m d (pathAt w x) ≤
      ENNReal.ofReal (exp ((m:ℝ)+4-d^2*n/4)) *
      ((pathAt w ⁻¹' initialWindow (m+4) n).indicator (1 : Ω → ℝ≥0∞) x +
        ENNReal.ofReal (exp (-slack n))) := by
  unfold liftedLine
  let y := fun j => pathAt w x j - d/2*K (pt j w) (pt n w)
  by_cases h : y ∈ linePrefix n (m+4) d
  · rw [indicator_of_mem h,Pi.one_apply,mul_one,bias,HalfPlane.tilt,pt_diag]
    have hn := h n le_rfl
    unfold y pathAt at hn
    rw [pt_diag] at hn
    by_cases he : -2*slack n ≤ pathAt w x n
    · have hwin : x ∈ pathAt w ⁻¹' initialWindow (m+4) n := by
        refine ⟨he,fun j hj => ?_⟩
        have hc := K_le_time n j w w
        rw [kernel_symm] at hc
        have hj' := h j hj
        unfold y at hj'
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d)]
      rw [indicator_of_mem hwin,Pi.one_apply,mul_add,mul_one]
      refine le_trans ?_ (le_add_right le_rfl)
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (show obs (pt n w) x ≤ m+4 by linarith)
        (by linarith : 0 ≤ d),Nat.cast_nonneg (α := ℝ) m]
    rw [mul_add]
    refine le_trans ?_ (le_add_left le_rfl)
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    unfold pathAt at he
    nlinarith [mul_lt_mul_of_pos_left (not_le.mp he) (by linarith : 0 < d),
      slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
  rw [indicator_of_notMem h,mul_zero]
  exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossBallot -/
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
local instance bCountPalmCrossBallot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossBallot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossBallot : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossBallot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def topWeight (m n : ℕ) (d : ℝ) :=
  ENNReal.ofReal (exp ((m:ℝ)+4-d^2*n/4))

theorem prefix_probability (w : B) (n m : ℕ) {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) :
    Pstd (pathAt w ⁻¹' linePrefix n (m+4) d) ≤
    topWeight m n d * (Pstd (walkTest w (m+4) n) + totalRate n + ENNReal.ofReal (exp (-slack n))) := by
  rw [prefix_law]
  have hm : Measurable (pathAt w) := measurable_pi_lambda _ fun _ => obs_meas _
  have hh := hm (window_meas (m+4) n)
  refine (lintegral_mono (μ := Pstd) (lifted_bound w n m hd hd')).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (measurable_one.indicator hh),
    lintegral_indicator_one hh,lintegral_const,measure_univ,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (window_prob _ _ _) le_rfl) (zero_le _)

def crossRate (m n : ℕ) :=
  envelope (m+4) n ^ 3 + totalRate n + ENNReal.ofReal (exp (-slack n))

theorem crossRate_sum (m : ℕ) : (∑' n, crossRate m n) ≠ ∞ := by
  unfold crossRate
  rw [ENNReal.tsum_add,ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨cube_summable _,error_summable⟩,
    slack_sum.tsum_ofReal_ne_top⟩

theorem pair_probability (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {a b L J : ℝ} {w z : B}, L ≤ m → 0 ≤ a → 0 ≤ b → b ≤ 2 →
    3 ≤ a+b → a+b ≤ 4 → ‖z.val-w.val‖ ≤ exp (-(n:ℝ)) →
    Pstd (crossEvent a b L J w z) ≤ topWeight m n (a+b-2) * crossRate m n := by
  filter_upwards [eventual_cube (m+4)] with n hn a b L J w z hm ha hb hb' hl hu h
  exact ((measure_mono (cross_prefix ha hb hb' hm J h)).trans
    (prefix_probability w n m (by linarith) (by linarith))).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hn w) le_rfl) le_rfl) (zero_le _))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossShell -/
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
local instance bCountPalmCrossShell : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossShell : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossShell : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossShell : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def layer (w : B) (n : ℕ) := {z : B | exp (-(n:ℝ)-1) < ‖z.val-w.val‖ ∧
    ‖z.val-w.val‖ ≤ exp (-(n:ℝ))}

def deficit (a b : ℝ) := ((2-a)^2+(2-b)^2)/4

theorem factor_bound {a b : ℝ} {w z : B} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : exp (-(n:ℝ)-1) < ‖z.val-w.val‖) :
    factor (√(a*b)) w z ≤ ENNReal.ofReal (exp (a*b/2*(n+1))) := by
  have hl := log_le_log (exp_pos _) h.le
  rw [log_exp] at hl
  unfold factor kernel
  simp only [Complex.ofReal_one,one_mul,Real.sq_sqrt (mul_nonneg ha hb)]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg ha hb)]

theorem shell_bound (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {a b L J : ℝ} {w z : B}, L ≤ m → 0 ≤ a → 0 ≤ b → a ≤ 2 → b ≤ 2 →
    3 ≤ a+b → z ∈ layer w n → crossDensity a b L J (w,z) ≤
    ENNReal.ofReal (exp (n + (m:ℝ) + 6 - deficit a b * n)) * crossRate m n := by
  filter_upwards [pair_probability m] with n hn a b L J w z hm ha hb ha' hb' hl hz
  have hu : a+b ≤ 4 := by linarith
  refine (mul_le_mul' (factor_bound ha hb hz.1) (hn hm ha hb hb' hl hu hz.2)).trans ?_
  rw [← mul_assoc,topWeight,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) (zero_le _)
  unfold deficit
  have hp := mul_le_mul ha' hb' hb (by norm_num)
  linear_combination hp / 2

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossArc -/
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
local instance bCountPalmCrossArc : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossArc : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossArc : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossArc : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


open CircleSupport

theorem rotated_uniform (u : B) : mCircle.map (rotate u) = mCircle := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (continuous_rotate u).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact circle_integral_rotate u f.continuous

def cap (w : B) (r : ℝ) := {z : B | ‖z.val-w.val‖ ≤ r}

theorem cap_meas (w : B) (r : ℝ) : MeasurableSet (cap w r) :=
  measurableSet_le (by fun_prop) measurable_const

theorem cap_mass (w : B) (r : ℝ) : mCircle (cap w r) ≤ ENNReal.ofReal r := by
  let u : B := ⟨1,norm_one⟩
  have he : rotate w ⁻¹' cap w r = cap u r := by
    ext z
    change ‖w.val*z.val-w.val‖ ≤ r ↔ ‖z.val-1‖ ≤ r
    rw [show w.val*z.val-w.val = w.val*(z.val-1) by ring,norm_mul,w.property,one_mul]
  rw [← rotated_uniform w,Measure.map_apply (continuous_rotate w).measurable (cap_meas w r),he,
    mCircle,Measure.smul_apply,smul_eq_mul,arc,Measure.map_apply measurable_point (cap_meas _ _),
    Measure.restrict_apply (measurable_point (cap_meas _ _))]
  have hs : RadialPairMoment.point ⁻¹' cap u r ∩ Ioc (-π) π ⊆ Icc (-π*r) (π*r) := by
    rintro x ⟨hx,hl,hu⟩
    change ‖(RadialPairMoment.point x).val - 1‖ ≤ r at hx
    have hc : 2 / π * |x| ≤ ‖(RadialPairMoment.point x).val - 1‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [chord_sq, mul_pow, div_pow, sq_abs]
      linear_combination 2 * cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hl.le,hu⟩)
    rw [div_mul_eq_mul_div] at hc
    have ht := (div_le_iff₀ pi_pos).mp (hc.trans hx)
    rw [neg_mul]
    exact abs_le.mp (by nlinarith [abs_nonneg x])
  refine (mul_le_mul_of_nonneg_left (measure_mono hs) (zero_le _)).trans ?_
  rw [Real.volume_Icc,show π*r- -π*r = 2*π*r by ring,ENNReal.ofReal_mul (show 0 ≤ 2*π by positivity),
    ← mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCover -/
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
local instance bCountPalmCrossCover : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCover : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCover : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCover : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem layer_meas (w : B) (n : ℕ) : MeasurableSet (layer w n) :=
  (measurableSet_lt (measurable_const (a := exp (-(n:ℝ)-1)))
    (by fun_prop : Measurable (fun z : B => ‖z.val-w.val‖))).inter (cap_meas w (exp (-(n:ℝ))))

theorem cover_layers (w : B) (N : ℕ) :
    cap w (exp (-(N:ℝ))) ≤ᵐ[mCircle] ⋃ j : ℕ, layer w (j+N) := by
  have hne : ∀ᵐ z ∂mCircle, z ≠ w := by simp [ae_iff]
  filter_upwards [hne] with z hz h
  have hp : 0 < ‖z.val-w.val‖ := norm_sub_pos_iff.mpr (mt Subtype.ext hz)
  have ht := log_le_log hp (show ‖z.val-w.val‖ ≤ exp (-(N:ℝ)) from h)
  rw [log_exp] at ht
  let n := ⌊-log ‖z.val-w.val‖⌋₊
  have hn : N ≤ n := Nat.le_floor (by linarith)
  refine mem_iUnion.mpr ⟨n-N,?_⟩
  rw [Nat.sub_add_cancel hn]
  constructor
  · apply (lt_log_iff_exp_lt hp).mp
    linarith [Nat.lt_floor_add_one (-log ‖z.val-w.val‖)]
  · apply (log_le_iff_le_exp hp).mp
    linarith [Nat.floor_le (show 0 ≤ -log ‖z.val-w.val‖ by linarith)]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossIntegral -/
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
local instance bCountPalmCrossIntegral : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossIntegral : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossIntegral : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossIntegral : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def residual (m : ℕ) (a b : ℝ) (N : ℕ) :=
  ENNReal.ofReal (exp ((m:ℝ)+6 - deficit a b * N))

theorem layer_energy (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {a b L J : ℝ} (w : B), L ≤ m → 0 ≤ a → 0 ≤ b → a ≤ 2 → b ≤ 2 →
    3 ≤ a+b → (∫⁻ z in layer w n, crossDensity a b L J (w,z) ∂mCircle) ≤
    residual m a b n * crossRate m n := by
  filter_upwards [shell_bound m] with n hn a b L J w hm ha hb ha' hb' hl
  refine (setLIntegral_mono' (layer_meas w n) (fun z hz => hn hm ha hb ha' hb' hl hz)).trans ?_
  rw [setLIntegral_const]
  have hv := (measure_mono (show layer w n ⊆ cap w (exp (-(n:ℝ))) from fun _ h => h.2)).trans
    (cap_mass w _)
  refine (mul_le_mul_of_nonneg_left hv (zero_le _)).trans ?_
  rw [mul_right_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
    show (n:ℝ)+m+6-deficit a b*n + -n = (m:ℝ)+6-deficit a b*n by ring]
  exact le_rfl

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTail -/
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
local instance bCountPalmCrossTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTail : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def remainderRate (m N : ℕ) := ∑' j : ℕ, crossRate m (j+N)

theorem remainderRate_zero (m : ℕ) : Tendsto (remainderRate m) atTop (𝓝 0) :=
  ENNReal.tendsto_sum_nat_add (crossRate m) (crossRate_sum m)

theorem residual_anti (m : ℕ) (a b : ℝ) : Antitone (residual m a b) := by
  intro i j h
  unfold residual
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h)
    (by unfold deficit; positivity)) _

theorem cap_energy (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ {a b L J : ℝ} (w : B), L ≤ m → 0 ≤ a → 0 ≤ b → a ≤ 2 → b ≤ 2 →
    3 ≤ a+b → (∫⁻ z in cap w (exp (-(N:ℝ))), crossDensity a b L J (w,z) ∂mCircle) ≤
    residual m a b N * remainderRate m N := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (layer_energy m)
  filter_upwards [eventually_ge_atTop k] with N hN a b L J w hm ha hb ha' hb' hl
  refine (lintegral_mono' (Measure.restrict_mono_ae (cover_layers w N)) le_rfl).trans ?_
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [remainderRate,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  have hj : N ≤ j+N := Nat.le_add_left _ _
  exact (hk _ (hN.trans hj) w hm ha hb ha' hb' hl).trans
    (mul_le_mul_of_nonneg_right (residual_anti m a b hj) (zero_le _))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossNearby -/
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
local instance bCountPalmCrossNearby : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossNearby : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossNearby : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossNearby : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


variable {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2)

def nearby (L J : ℝ) (N : ℕ) :=
  ∫⁻ x, ∫⁻ w in confined L x, (sub_limit hc hd x : Measure B)
    (cap w (exp (-(N:ℝ))) ∩ confined J x) ∂(sub_limit ha hb x : Measure B) ∂Pstd

theorem nearby_kernel (L J : ℝ) (N : ℕ) : nearby ha hb hc hd L J N =
    ∫⁻ w, ∫⁻ z in cap w (exp (-(N:ℝ))), crossDensity a b L J (w,z) ∂mCircle ∂mCircle := by
  refine Eq.trans ?_ ((confined_kernel ha hb hc hd L J
    (measurable_one.indicator (close_meas N))).trans ?_)
  · refine lintegral_congr fun x => lintegral_congr fun w => ?_
    change _ = ∫⁻ z in confined J x,
      (cap w (exp (-(N:ℝ)))).indicator (1 : B → ℝ≥0∞) z ∂(sub_limit hc hd x : Measure B)
    rw [lintegral_indicator_one (cap_meas _ _),Measure.restrict_apply (cap_meas _ _)]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_indicator (cap_meas _ _)]
  refine lintegral_congr fun z => ?_
  by_cases h : closePair N (w,z)
  · rw [indicator_of_mem (show (w,z) ∈ {p | closePair N p} from h),
      indicator_of_mem (show z ∈ cap w _ from h),Pi.one_apply,one_mul]
  · rw [indicator_of_notMem (show (w,z) ∉ {p | closePair N p} from h),
      indicator_of_notMem (show z ∉ cap w (exp (-(N:ℝ))) from h),zero_mul]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossUniform -/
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
local instance bCountPalmCrossUniform : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossUniform : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossUniform : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossUniform : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem nearby_bound (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ {a b L J : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    L ≤ m → 3 ≤ a+b → nearby ha hb hc hd L J N ≤ residual m a b N * remainderRate m N := by
  filter_upwards [cap_energy m] with N hN a b L J ha hb hc hd hm hl
  rw [nearby_kernel]
  refine (lintegral_mono (fun w => hN (J := J) w hm ha.le hc.le hb.le hd.le hl)).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem nearby_uniform (m : ℕ) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {a b L J : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    L ≤ m → 3 ≤ a+b → nearby ha hb hc hd L J N < ε := by
  have ht : Tendsto (fun N => ENNReal.ofReal (exp ((m:ℝ)+6)) * remainderRate m N)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (remainderRate_zero m)
      (Or.inr (ENNReal.ofReal_ne_top (r := exp ((m:ℝ)+6))))
  filter_upwards [nearby_bound m,ht.eventually (gt_mem_nhds he)] with N hn he' a b L J ha hb hc hd hm hl
  refine (hn ha hb hc hd hm hl).trans_lt (lt_of_le_of_lt ?_ he')
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (sub_le_self _ (by unfold deficit; positivity)))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFar -/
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
local instance bCountPalmCrossFar : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFar : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFar : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFar : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem far_factor (N : ℕ) {a b : ℝ} {w z : B} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 2) (hb' : b ≤ 2) (hz : z ∉ cap w (exp (-(N:ℝ)))) (L J : ℝ) :
    crossDensity a b L J (w,z) ≤ ENNReal.ofReal (exp (2*((N:ℝ)+1))) := by
  have hh : exp (-(N:ℝ)-1) < ‖z.val-w.val‖ := by
    exact lt_trans (exp_lt_exp.mpr (by linarith : -(N:ℝ)-1 < -N)) (lt_of_not_ge hz)
  unfold crossDensity
  refine (mul_le_mul' (factor_bound ha hb hh) prob_le_one).trans ?_
  rw [mul_one]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  linarith [mul_le_mul ha' hb' hb (by norm_num)]

theorem trapped_bound (m : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ {a b L J : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b) (hd : b < 2),
    L ≤ m → 3 ≤ a+b → (∫⁻ x, trapped ha hb L x * trapped hc hd J x ∂Pstd) ≤ C := by
  obtain ⟨N,hN⟩ := (nearby_uniform m zero_lt_one).exists
  let D := ENNReal.ofReal (exp (2*((N:ℝ)+1)))
  refine ⟨1+D, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩,?_⟩
  intro a b L J ha hb hc hd hm hl
  have hn := hN (J := J) ha hb hc hd hm hl
  rw [nearby_kernel] at hn
  rw [trapped_moment]
  let A (w : B) := cap w (exp (-(N:ℝ)))
  let f (w z : B) := crossDensity a b L J (w,z)
  calc
    _ ≤ ∫⁻ w, (∫⁻ z in A w, f w z ∂mCircle) + D ∂mCircle := by
      apply lintegral_mono
      intro w
      change (∫⁻ z, f w z ∂mCircle) ≤ (∫⁻ z in A w, f w z ∂mCircle) + D
      rw [← lintegral_add_compl (f w) (cap_meas w (exp (-(N:ℝ))))]
      apply add_le_add le_rfl
      refine (setLIntegral_mono' (cap_meas _ _).compl
        (fun z hz => far_factor N ha.le hc.le hb.le hd.le hz L J)).trans ?_
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right (zero_le _) prob_le_one
    _ ≤ 1+D := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add hn.le le_rfl

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
