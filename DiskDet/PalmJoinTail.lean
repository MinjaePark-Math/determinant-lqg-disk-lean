import DiskDet.PalmJoinMark

/-! ## PalmJoinCut -/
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
local instance bCountPalmJoinCut : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinCut : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinCut : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinCut : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def joinIntegral (n M : ℕ) (a b L : ℝ) :=
  ∫ y, smooth (stages M) 2 (markedWall n (forkWall n a b L))
    (fun i => (tree n).val y i - (2:ℝ)^2/2 * 4) ∂treeLaw

theorem join_estimate {n : ℕ} {w z : B} (h : z ∈ layer w n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2)
    (L : ℝ) (M : ℕ) (hm : n < M) :
    (Pstd).real (crossEvent a b L L w z) * exp (-1-penalty) ≤ joinIntegral n M a b L := by
  let f := markedWall n (forkWall n a b L)
  refine le_trans ?_ (ensemble_compare (twoSample w z) (tree n) 4
    (tree_order n h.1.le) (tree_diag n w z) (stages M) 2 f)
  have hs := crossEvent_meas a b L L w z
  rw [← smul_eq_mul,← integral_indicator_const _ hs]
  apply integral_mono ((integrable_const _).indicator hs)
  · refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · have ht := (twoSample w z).meas
      have hh : Measurable (smooth (stages M) 2 f) := by unfold smooth charge;fun_prop
      exact (hh.comp ht).aestronglyMeasurable
    filter_upwards with x
    have ht := smooth_mem (stages M) 2 f ((twoSample w z).val x)
    exact (Real.norm_of_nonneg ht.1).le.trans ht.2
  intro x
  by_cases hx : x ∈ crossEvent a b L L w z
  · rw [indicator_of_mem hx]
    exact mark_pass n M hm (fork_pass ha hb hc hd h.2 hx)
  rw [indicator_of_notMem hx]
  exact (smooth_mem _ _ _ _).1

def joinCut (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :=
  exp (-exp (4 * (pathAt baseRay p.1 n + pathAt baseRay p.2 2 + (a+b-2)*n - L - 12) - 2))

theorem joinCut_meas (n : ℕ) (a b L : ℝ) : Measurable (joinCut n a b L) := by
  have h (j : ℕ) : Measurable fun x => pathAt baseRay x j := obs_meas _
  unfold joinCut
  exact ((((((h n).comp measurable_fst).add ((h 2).comp measurable_snd)).add_const _).sub_const _
    |>.sub_const _ |>.const_mul _ |>.sub_const _).exp.neg).exp

theorem joinCut_mem (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :
    joinCut n a b L p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)⟩

theorem joinCut_id (n : ℕ) (a b L : ℝ) (p : Ω × Ω) {x y : Ω}
    (hx : x ∉ exceptional) (hy : y ∉ exceptional) :
    exp (-charge 2 (forkWall n a b L)
      (fun j => (tree n).val (p,x,y) j - (↑(2:ℕ):ℝ)^2/2*4) (n,false)) =
      joinCut n a b L p := by
  have hv : (tree n).val (p,x,y) (n,false) =
      pathAt baseRay p.1 n + pathAt baseRay p.2 2 := by
    change pathAt baseRay p.1 (min n n) + pathAt baseRay p.2 2 +
      (pathAt baseRay x (n-n) + pathAt baseRay y 0) = _
    rw [min_self,Nat.sub_self,origin hx,origin hy,add_zero,add_zero]
  simp only [charge,forkWall,trunkTime,hv,joinCut,Nat.cast_ofNat,min_self,Bool.false_eq_true,↓reduceIte]
  ring_nf

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinFactor -/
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
local instance bCountPalmJoinFactor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinFactor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinFactor : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinFactor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem join_factor (n M : ℕ) (hm : n < M) (a b L : ℝ) :
    joinIntegral n M a b L =
      ∫ p, joinCut n a b L p * ((∫ x, branchWeight n M 2 (margin 2 (forkWall n a b L)) false p x ∂Pstd) *
        (∫ y, branchWeight n M 2 (margin 2 (forkWall n a b L)) true p y ∂Pstd))
        ∂((Pstd).prod Pstd) := by
  let f := markedWall n (forkWall n a b L)
  let F := fun p => smooth (stages M) 2 f (fun j => (tree n).val p j - (2:ℝ)^2/2*4)
  have hi : Integrable F treeLaw := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · have ht := (tree n).meas
      have hh : Measurable (smooth (stages M) 2 f) := by unfold smooth charge;fun_prop
      exact (hh.comp (measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp ht).sub_const _)).aestronglyMeasurable
    filter_upwards with p
    have he := smooth_mem (stages M) 2 f (fun j => (tree n).val p j - (2:ℝ)^2/2*4)
    exact (Real.norm_of_nonneg he.1).le.trans he.2
  unfold treeLaw at hi
  refine (integral_prod F hi).trans ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_prod_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular_ae,
    Measure.quasiMeasurePreserving_snd.ae regular_ae] with q hx hy
  unfold F f
  rw [mark_split n M hm]
  exact congrArg₂ (· * ·) (joinCut_id n a b L p hx hy) (split_twigs n M 2 (margin 2 (forkWall n a b L)) p hx hy)

theorem finite_join (n M : ℕ) (hm : n < M) (a b L : ℝ) :
    ENNReal.ofReal (joinIntegral n M a b L) ≤
      ∫⁻ p, ENNReal.ofReal (joinCut n a b L p) * (massAt n M a b L false p * massAt n M a b L true p) ∂((Pstd).prod Pstd) := by
  let F := fun r p x => branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x
  have hp (r p x) : 0 ≤ F r p x := (exp_pos _).le
  have h (r p) : 0 ≤ ∫ x, F r p x ∂Pstd := integral_nonneg (hp r p)
  rw [join_factor n M hm]
  refine (real_to_mass _ _ (fun p => mul_nonneg (joinCut_mem n a b L p).1 (mul_nonneg (h false p) (h true p)))).trans ?_
  apply lintegral_mono
  intro p
  dsimp only
  rw [ENNReal.ofReal_mul (joinCut_mem n a b L p).1,ENNReal.ofReal_mul (h false p)]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact mul_le_mul (real_to_mass _ _ (hp false p)) (real_to_mass _ _ (hp true p)) (zero_le _) (zero_le _)


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinEnd -/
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
local instance bCountPalmJoinEnd : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinEnd : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinEnd : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinEnd : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem end_join {n : ℕ} {w z : B} (h : z ∈ layer w n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2) (L : ℝ) :
    Pstd (crossEvent a b L L w z) * ENNReal.ofReal (exp (-1-penalty)) ≤
      ∫⁻ p, ENNReal.ofReal (joinCut n a b L p) * (massEnd n a b L false p * massEnd n a b L true p) ∂((Pstd).prod Pstd) := by
  have ht : Tendsto (fun M => ∫⁻ p, ENNReal.ofReal (joinCut n a b L p) * (massAt n M a b L false p * massAt n M a b L true p)
      ∂((Pstd).prod Pstd)) atTop (𝓝 (∫⁻ p, ENNReal.ofReal (joinCut n a b L p) * (massEnd n a b L false p * massEnd n a b L true p)
      ∂((Pstd).prod Pstd))) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun M => (joinCut_meas n a b L).ennreal_ofReal.mul ((massAt_meas n M a b L false).mul (massAt_meas n M a b L true)))
      (fun M => ae_of_all _ fun p => (mul_le_mul (ENNReal.ofReal_le_one.mpr (joinCut_mem n a b L p).2) (mul_le_mul (massAt_le n M a b L false p) (massAt_le n M a b L true p) (zero_le _) (zero_le _)) (zero_le _) (zero_le _)).trans (by simp))
      (by simp)
    filter_upwards with p
    have hf (r) := ne_top_of_le_ne_top ENNReal.one_ne_top (massEnd_le n a b L r p)
    apply ENNReal.Tendsto.const_mul _ (Or.inr ENNReal.ofReal_ne_top)
    exact ENNReal.Tendsto.mul (mass_limit n a b L false p) (Or.inr (hf true))
      (mass_limit n a b L true p) (Or.inr (hf false))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop n] with M hm
  refine le_trans ?_ (finite_join n M hm a b L)
  have hy := ENNReal.ofReal_le_ofReal (join_estimate h ha hb hc hd L M hm)
  rwa [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal] at hy

theorem scaled_join : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {w z : B}, z ∈ layer w n → ∀ {a b : ℝ},
    a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 → ∀ L : ℝ,
    ((criticalScale a:ℝ≥0∞) * criticalScale b) *
      (Pstd (crossEvent a b L L w z) * ENNReal.ofReal (exp (-1-penalty))) ≤
        ∫⁻ p, ENNReal.ofReal (joinCut n a b L p) * (trunkBill C n a b L p)^2 ∂((Pstd).prod Pstd) := by
  obtain ⟨C,hC,h⟩ := paid_branch
  refine ⟨C,hC,?_⟩
  intro n w z hz a b ha hb ha' hb' L
  have ht := end_join hz (by linarith : 0 ≤ a) ha.le (by linarith : 0 ≤ b) hb.le L
  refine (mul_le_mul_of_nonneg_left ht (zero_le _)).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [mul_left_comm _ (ENNReal.ofReal _),mul_mul_mul_comm (criticalScale a:ℝ≥0∞),sq]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact mul_le_mul (h n a b L false p ha ha') (h n a b L true p hb hb') (zero_le _) (zero_le _)


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinLog -/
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
local instance bCountPalmJoinLog : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinLog : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinLog : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinLog : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def tax (d L z : ℝ) (y : Ω) (i : ℕ) :=
  exp (4*(y i + z + d*i - L - 12 - slack i/4)-2)

def joinLog (n : ℕ) (d L z : ℝ) (y : Ω) :=
  -exp (4*(y n + z + d*n - L - 12)-2) -
  (∑ i ∈ Finset.range (n+1), tax d L z y i) + (L+14-d*n-y n-z+slack n/4)/16

def joinValue (C : ℝ) (n : ℕ) (d L z : ℝ) (y : Ω) :=
  ENNReal.ofReal ((C/2)^2 * exp (joinLog n d L z y))

theorem joinValue_meas (C : ℝ) (n : ℕ) (d L : ℝ) :
    Measurable fun p : Ω × ℝ => joinValue C n d L p.2 p.1 := by
  unfold joinValue joinLog tax
  fun_prop

theorem tax_eq (a b L : ℝ) (p : Ω × Ω) (i : ℕ) :
    tax (a+b-2) L (pathAt baseRay p.2 2) (pathAt baseRay p.1) i =
      2 * trunkTax a b L p i := by
  unfold tax trunkTax
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  ring

theorem joinValue_eq (C : ℝ) (hC : 0 < C) (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :
    ENNReal.ofReal (joinCut n a b L p) * (trunkBill C n a b L p)^2 =
      joinValue C n (a+b-2) L (pathAt baseRay p.2 2) (pathAt baseRay p.1) := by
  unfold trunkBill trunkPass joinCut joinValue joinLog height
  simp_rw [tax_eq,← Finset.mul_sum]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [sub_eq_add_neg,exp_add]
  simp only [mul_pow,← exp_nat_mul]
  push_cast
  rw [show (L+14-(a+b-2)*n-pathAt baseRay p.1 n-pathAt baseRay p.2 2+slack n/4)/16 =
    2*((L+1+13+(2-a-b)*n-pathAt baseRay p.1 n-pathAt baseRay p.2 2+slack n/4)/32) by ring]
  simp only [sub_eq_add_neg,exp_add]
  ring_nf

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinNoise -/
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
local instance bCountPalmJoinNoise : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinNoise : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinNoise : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinNoise : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def noiseFactor (z : ℝ) := ENNReal.ofReal (exp (2*|z|))
def noiseMass := ∫⁻ x, noiseFactor (pathAt baseRay x 2) ∂Pstd

theorem noise_integrable : noiseMass ≠ ∞ := by
  let v := pt 2 baseRay
  let f := fun (s : ℝ) (x : Ω) => ENNReal.ofReal (exp (s*obs v x))
  have hf (s) : Measurable (f s) := (measurable_const.mul (obs_meas _)).exp.ennreal_ofReal
  have hg (s) : (∫⁻ x, f s x ∂Pstd) ≠ ∞ := by
    unfold f v
    rw [exp_mean (pt_lt _ _)]
    exact ENNReal.ofReal_ne_top
  have h : noiseMass ≤ ∫⁻ x, f 2 x + f (-2) x ∂Pstd := by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (exp (2*|obs v x|)) ≤ f 2 x + f (-2) x
    rcases le_total 0 (obs v x) with he|he
    · rw [abs_of_nonneg he]
      exact le_add_right le_rfl
    rw [abs_of_nonpos he,mul_neg,← neg_mul]
    exact le_add_left le_rfl
  rw [lintegral_add_left (hf _)] at h
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg _,hg _⟩) h

theorem join_swap (C : ℝ) (n : ℕ) (d L : ℝ) :
    (∫⁻ p : Ω × Ω, joinValue C n d L (pathAt baseRay p.2 2) (pathAt baseRay p.1)
      ∂((Pstd).prod Pstd)) =
    ∫⁻ y, ∫⁻ x, joinValue C n d L (pathAt baseRay y 2) (pathAt baseRay x) ∂Pstd ∂Pstd := by
  have hm : Measurable (pathAt baseRay) := measurable_pi_lambda _ fun _ => obs_meas _
  let g : Ω × Ω → Ω × ℝ := fun p => (pathAt baseRay p.1, pathAt baseRay p.2 2)
  have hg : Measurable g := (hm.comp measurable_fst).prodMk
    (((measurable_pi_apply 2).comp hm).comp measurable_snd)
  let F := fun p : Ω × ℝ => joinValue C n d L p.2 p.1
  have h : Measurable (F ∘ g) := (joinValue_meas C n d L).comp hg
  exact lintegral_prod_symm (μ := Pstd) (ν := Pstd) (F ∘ g) h.aemeasurable

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinShift -/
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
local instance bCountPalmJoinShift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinShift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinShift : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinShift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def shiftedRay (n : ℕ) (d : ℝ) (y : Ω) (i : ℕ) :=
  y i - d/2 * K (pt i baseRay) (pt n baseRay)

theorem shifted_end (n : ℕ) (d : ℝ) (y : Ω) :
    shiftedRay n d y n + d*n = y n := by
  rw [shiftedRay,pt_diag]
  ring

theorem shifted_prefix (n i : ℕ) {d : ℝ} (hd : 1 ≤ d) (hu : d ≤ 2) (y : Ω) :
    y i ≤ shiftedRay n d y i + d*i + 4 := by
  have h := K_le_time n i baseRay baseRay
  rw [kernel_symm] at h
  unfold shiftedRay
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ d)]

theorem shifted_law (C : ℝ) (n : ℕ) (d L z : ℝ) :
    (∫⁻ x, joinValue C n d L z (pathAt baseRay x) ∂Pstd) =
    ∫⁻ x, bias d (pt n baseRay) x *
      joinValue C n d L z (shiftedRay n d (pathAt baseRay x)) ∂Pstd := by
  have hg : Measurable (shiftedRay n d) := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply j).sub_const _
  have hf : Measurable (joinValue C n d L z) := by
    unfold joinValue joinLog tax
    fun_prop
  have hh := hf.comp hg
  have he := tilt_test (fun j => pt j baseRay) (fun _ => pt_lt _ _)
    (pt_lt n baseRay) d hh
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro x
  simp only [Function.comp_apply]
  apply congrArg (joinValue C n d L z)
  funext i
  simp only [shiftedRay,add_sub_cancel_right]
  rfl

def balance (d L z s t : ℝ) :=
  d/2*t - exp (4*(t+z-L-12)-2) + (L+14-t-z+s/4)/16

theorem log_balance (n : ℕ) (d L z : ℝ) (y : Ω) :
    d/2*y n + joinLog n d L z (shiftedRay n d y) =
    balance d L z (slack n) (y n) -
      ∑ i ∈ Finset.range (n+1), tax d L z (shiftedRay n d y) i := by
  unfold joinLog balance
  rw [show shiftedRay n d y n = y n-d*n by linarith [shifted_end n d y]]
  ring_nf

theorem balance_top {d L : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) (hL : 0 ≤ L)
    (z s t : ℝ) : balance d L z s t ≤ L+15+|z|+s/64 := by
  have hv (v : ℝ) : (d/2-1/16)*v - exp (4*v-2) ≤ 1 := by
    rcases le_total v 0 with h|h
    · nlinarith [exp_pos (4*v-2),mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ d/2-1/16) h]
    nlinarith [add_one_le_exp (4*v-2)]
  unfold balance
  have hz : -(d/2)*z ≤ |z| := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs z) (by linarith : 0 ≤ d/2),
      mul_le_mul_of_nonneg_right hd' (abs_nonneg z)]
  nlinarith [hv (t+z-L-12)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinWindow -/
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
local instance bCountPalmJoinWindow : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinWindow : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinWindow : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinWindow : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def joinWall (m n : ℕ) := m + 18 + ⌈2 * slack n⌉₊

def joinMax (m n : ℕ) (z : ℝ) := (m:ℝ) + 15 + 2*|z| + slack n/64

theorem balance_low {d : ℝ} (hd : 1 ≤ d) (m n : ℕ) (z t : ℝ)
    (ht : t < -2*slack n) :
    balance d m z (slack n) t ≤ joinMax m n z - 5/8 * slack n := by
  unfold balance joinMax
  have hs := slack_nonneg n
  have hh := mul_le_mul_of_nonpos_right hd (by linarith : t ≤ 0)
  linarith [exp_pos (4*(t+z-m-12)-2),neg_le_abs z,abs_nonneg z,Nat.cast_nonneg (α := ℝ) m]

theorem prefix_tax {d : ℝ} (hd : 1 ≤ d) (hu : d ≤ 2) (m n : ℕ) (z : ℝ) (y : Ω)
    (hz : |z| ≤ slack n) {i : ℕ} (hi : i ≤ n) (hy : (joinWall m n:ℝ)+4 < y i) :
    5/8 * slack n ≤ ∑ j ∈ Finset.range (n+1), tax d m z (shiftedRay n d y) j := by
  refine le_trans ?_ (Finset.single_le_sum (f := tax d m z (shiftedRay n d y))
    (fun _ _ => (exp_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hs : slack i ≤ slack n := by
    unfold slack
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (add_le_add_right (by exact_mod_cast hi : (i:ℝ) ≤ n) _)) (by norm_num)
  unfold joinWall at hy
  push_cast at hy
  unfold tax
  refine le_trans ?_ (add_one_le_exp _)
  linarith [shifted_prefix n i hd hu y,slack_nonneg n,neg_le_abs z,Nat.le_ceil (2*slack n)]

theorem join_top {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) (m n : ℕ) (z : ℝ) (y : Ω) :
    d/2*y n + joinLog n d m z (shiftedRay n d y) ≤ joinMax m n z := by
  rw [log_balance]
  have hp : 0 ≤ ∑ i ∈ Finset.range (n+1), tax d m z (shiftedRay n d y) i :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  unfold joinMax
  linarith [balance_top hd hd' (Nat.cast_nonneg (α := ℝ) m) z (slack n) (y n),abs_nonneg z]

theorem join_out {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) (m n : ℕ) (z : ℝ) (y : Ω)
    (hy : y ∉ initialWindow (joinWall m n) n) :
    d/2*y n + joinLog n d m z (shiftedRay n d y) ≤ joinMax m n z - 5/8 * slack n := by
  rw [log_balance]
  have hp : 0 ≤ ∑ i ∈ Finset.range (n+1), tax d m z (shiftedRay n d y) i :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have he := balance_top hd hd' (Nat.cast_nonneg (α := ℝ) m) z (slack n) (y n)
  by_cases hz : |z| ≤ slack n
  · by_cases hu : -2*slack n ≤ y n
    · obtain ⟨i,hi,hv⟩ : ∃ i ≤ n, (joinWall m n:ℝ)+4 < y i := by
        by_contra! h
        exact hy ⟨hu,h⟩
      unfold joinMax
      linarith [prefix_tax hd hd' m n z y hz hi hv,abs_nonneg z]
    exact (sub_le_self _ hp).trans (balance_low hd m n z _ (lt_of_not_ge hu))
  unfold joinMax
  linarith [slack_nonneg n]

def front (C : ℝ) (m n : ℕ) (d z : ℝ) :=
  ENNReal.ofReal ((C/2)^2 * exp (joinMax m n z - d^2*n/4))

def back (n : ℕ) := ENNReal.ofReal (exp (-(5/8)*slack n))

theorem biased_le {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 2) (C : ℝ) (m n : ℕ) (z : ℝ) (x : Ω) :
    bias d (pt n baseRay) x * joinValue C n d m z (shiftedRay n d (pathAt baseRay x)) ≤
      front C m n d z *
        ((pathAt baseRay ⁻¹' initialWindow (joinWall m n) n).indicator (1 : Ω → ℝ≥0∞) x +
        back n) := by
  rw [bias,HalfPlane.tilt,pt_diag,joinValue,← ENNReal.ofReal_mul (exp_pos _).le,mul_left_comm,
    ← exp_add]
  by_cases hx : x ∈ pathAt baseRay ⁻¹' initialWindow (joinWall m n) n
  · rw [indicator_of_mem hx,Pi.one_apply,mul_add,mul_one]
    refine le_trans ?_ (le_add_right le_rfl)
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply exp_le_exp.mpr
    change d/2 * pathAt baseRay x n - _ + _ ≤ _
    linarith [join_top hd hd' m n z (pathAt baseRay x)]
  rw [indicator_of_notMem hx,zero_add,front,back,← ENNReal.ofReal_mul (by positivity),
    mul_assoc,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  change d/2 * pathAt baseRay x n - _ + _ ≤ _
  linarith [join_out hd hd' m n z (pathAt baseRay x) hx]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinRate -/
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
local instance bCountPalmJoinRate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinRate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinRate : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinRate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def joinRate (m n : ℕ) :=
  ENNReal.ofReal (exp (slack n/64)) * (envelope (joinWall m n) n ^ 3 + totalRate n + back n)

theorem wall_constant (m n : ℕ) : constantRate (joinWall m n) ≤
    exp (slack n/192) * constantRate (m+500) := by
  have hs := slack_nonneg n
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * slack n by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (slack n/192))
    (show 0 ≤ constantRate (m+500) by unfold constantRate; positivity))
  unfold joinWall constantRate
  push_cast
  nlinarith [show 0 ≤ slack n * exp 13 by positivity, Nat.cast_nonneg (α := ℝ) m]

theorem back_power {n : ℕ} (hn : 1 ≤ n) :
    exp (-(5/8)*slack n) ≤ (n:ℝ)^(-5/4:ℝ) := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)),slack]
  apply exp_le_exp.mpr
  linarith [log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ (n:ℝ)+1)]

theorem join_rate_bound (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    joinRate m n ≤ ENNReal.ofReal (exp ((4*log 2 + 0 + 10)/64) *
      (constantRate (m+500)^3 + 2*exp 13 + 1) * (n:ℝ)^(-19/16:ℝ)) := by
  have hc : 0 ≤ constantRate (joinWall m n) := by unfold constantRate;positivity
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := slack_nonneg n
  unfold joinRate envelope back
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (error_strong n)) (ENNReal.ofReal_le_ofReal (back_power hn))) (zero_le _)) ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-5/12:ℝ)*(↑(3:ℕ):ℝ) = -5/4 by norm_num,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := pow_le_pow_left₀ hc (wall_constant m n) 3
  rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)*(slack n/192) = slack n/64 by push_cast;ring] at h₁
  have h₂ : 1 ≤ exp (slack n/64) := one_le_exp_iff.mpr (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (slack_power hn) (by positivity : 0 ≤ 2*exp 13)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*exp 13 + 1 by positivity)
  refine le_trans (b := price 0 n * ((constantRate (m+500)^3 + 2*exp 13 + 1) *
    (n:ℝ)^(-5/4:ℝ))) ?_ ?_
  · have he : price 0 n = exp (slack n/64) * exp (slack n/64) * exp (10/64) := by
      rw [price,← exp_add,← exp_add];push_cast;ring_nf
    rw [he,mul_assoc (exp _) (exp _),mul_assoc (exp _) (_ * _) (_ * _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_assoc]
    have hi := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 10/64))
      (exp_pos (slack n/64)).le
    linarith only [h₃,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n:ℝ)^(-5/4:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ (n:ℝ)^(-5/4:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hi (show 0 ≤ (constantRate (m+500)^3 + 2*exp 13 + 1) *
        (n:ℝ)^(-5/4:ℝ) by unfold constantRate; positivity)]
  · refine (mul_le_mul_of_nonneg_right (price_le 0 hn)
      (by unfold constantRate;positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.rpow_add hp]
    norm_num

theorem join_ray : ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (C d z : ℝ), 1 ≤ d → d ≤ 2 →
    (∫⁻ x, joinValue C n d m z (pathAt baseRay x) ∂Pstd) ≤
      ENNReal.ofReal ((C/2)^2 * exp (m + 15 + 2*|z| - d^2*n/4)) * joinRate m n := by
  filter_upwards [cube_all] with n hn m C d z hd hd'
  rw [shifted_law]
  have hm : Measurable (pathAt baseRay) := measurable_pi_lambda _ fun _ => obs_meas _
  have hh := hm (window_meas (joinWall m n) n)
  refine (lintegral_mono (μ := Pstd) (biased_le hd hd' C m n z)).trans ?_
  rw [lintegral_const_mul' _ _ (show front C m n d z ≠ ∞ from ENNReal.ofReal_ne_top),
    lintegral_add_left (measurable_one.indicator hh),lintegral_indicator_one hh,
    lintegral_const,measure_univ,mul_one,joinRate,← mul_assoc]
  have he : front C m n d z =
      ENNReal.ofReal ((C/2)^2 * exp (m + 15 + 2*|z| - d^2*n/4)) *
        ENNReal.ofReal (exp (slack n/64)) := by
    rw [front,joinMax,← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add]
    ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add ((window_prob _ _ _).trans
    (add_le_add (hn (joinWall m n) baseRay) le_rfl)) le_rfl) (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinCost -/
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
local instance bCountPalmJoinCost : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinCost : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinCost : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinCost : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem joinRate_fin (m n : ℕ) : joinRate m n ≠ ∞ := by
  unfold joinRate envelope back totalRate errorRate
  finiteness

theorem join_summable (m : ℕ) : (∑' n, joinRate m n) ≠ ∞ := by
  let c := exp ((4*log 2 + 0 + 10)/64) * (constantRate (m+500)^3 + 2*exp 13 + 1)
  have hs : Summable (fun n : ℕ => c*(n:ℝ)^(-19/16:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  have h : ∀ n : ℕ, joinRate m n ≤ (if n = 0 then joinRate m 0 else 0) +
      ENNReal.ofReal (c*(n:ℝ)^(-19/16:ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      rw [if_pos rfl]
      exact le_add_right le_rfl
    exact le_add_left (join_rate_bound m (by omega : 1 ≤ n))
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_add,tsum_ite_eq]
  exact ENNReal.add_ne_top.mpr ⟨joinRate_fin m 0,hs.tsum_ofReal_ne_top⟩

def joinPrice (C : ℝ) (m : ℕ) :=
  ENNReal.ofReal ((C/2)^2 * exp ((m:ℝ)+15)) * noiseMass

theorem joinPrice_fin (C : ℝ) (m : ℕ) : joinPrice C m ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top noise_integrable

theorem join_cost (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {C a b : ℝ},
    0 < C → 1 ≤ a+b-2 → a+b-2 ≤ 2 →
    (∫⁻ p, ENNReal.ofReal (joinCut n a b m p) * (trunkBill C n a b m p)^2 ∂((Pstd).prod Pstd)) ≤
      ENNReal.ofReal (exp (-(a+b-2)^2*n/4)) * joinPrice C m * joinRate m n := by
  filter_upwards [join_ray] with n hn C a b hC hd hd'
  simp_rw [joinValue_eq C hC]
  rw [join_swap]
  refine (lintegral_mono (μ := Pstd) fun y =>
    hn m C (a+b-2) (pathAt baseRay y 2) hd hd').trans ?_
  have he (z : ℝ) : ENNReal.ofReal ((C/2)^2 * exp (m+15+2*|z|-(a+b-2)^2*n/4)) =
      ENNReal.ofReal (exp (-(a+b-2)^2*n/4)) *
        (ENNReal.ofReal ((C/2)^2*exp ((m:ℝ)+15)) * noiseFactor z) := by
    rw [noiseFactor,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (exp_pos _).le,
      mul_assoc,← exp_add,mul_left_comm,← exp_add]
    ring_nf
  simp_rw [he]
  rw [lintegral_mul_const' _ _ (joinRate_fin m n),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinShell -/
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
local instance bCountPalmJoinShell : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinShell : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinShell : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinShell : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem join_cancel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 2) (hb' : b ≤ 2)
    {n : ℕ} {w z : B} (hz : z ∈ layer w n) :
    factor (√(a*b)) w z * ENNReal.ofReal (exp (-(a+b-2)^2*n/4)) ≤
      ENNReal.ofReal (exp n) * ENNReal.ofReal (exp 2) := by
  refine (mul_le_mul_of_nonneg_right (factor_bound ha hb hz.1) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hp := mul_le_mul ha' hb' hb (by norm_num)
  have hq : 0 ≤ ((2-a)^2+(2-b)^2)*n := by positivity
  linear_combination hp/2 + hq/4

theorem normalized_shell (m : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {a b : ℝ} {w z : B}, a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 →
        z ∈ layer w n → normalizedPair m a b (w,z) ≤
          ENNReal.ofReal (exp n) * c * joinRate m n := by
  obtain ⟨C,hC,h⟩ := scaled_join
  let t := ENNReal.ofReal (exp (1+penalty))
  have ht : t ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (exp 2) * t * joinPrice C m,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) (joinPrice_fin _ _),?_⟩
  filter_upwards [join_cost m] with n hn a b w z ha hb ha' hb' hz
  have he := (h hz ha hb ha' hb' m).trans (hn hC (by linarith) (by linarith))
  have ht' : t * ENNReal.ofReal (exp (-1-penalty)) = 1 := by
    unfold t
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      show 1+penalty+(-1-penalty) = 0 by ring,exp_zero,ENNReal.ofReal_one]
  have hf := join_cancel (by linarith : 0 ≤ a) (by linarith : 0 ≤ b) ha.le hb.le hz
  unfold normalizedPair crossDensity
  calc
    _ = factor (√(a*b)) w z * t * ((criticalScale a:ℝ≥0∞) * criticalScale b *
        (Pstd (crossEvent a b m m w z) * ENNReal.ofReal (exp (-1-penalty)))) := by
      conv_lhs => rw [← mul_one (_ * _),← ht']
      ac_rfl
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left he (zero_le _)).trans ?_
      rw [← mul_assoc,← mul_assoc, mul_right_comm (factor _ _ _) t,← mul_assoc (ENNReal.ofReal (exp n)),
        ← mul_assoc (ENNReal.ofReal (exp n))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hf (zero_le _)) (zero_le _)) (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinTail -/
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
local instance bCountPalmJoinTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinTail : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem joined_cap (m : ℕ) :
    ∃ rate : ℕ → ℝ≥0∞, Tendsto rate atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {a b : ℝ} (w : B), a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 →
        (∫⁻ z in cap w (exp (-(N:ℝ))), normalizedPair m a b (w,z) ∂mCircle) ≤ rate N := by
  obtain ⟨c,hc,h⟩ := normalized_shell m
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  refine ⟨fun N => c * ∑' j : ℕ, joinRate m (j+N),?_,?_⟩
  · simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_sum_nat_add _ (join_summable m)) (Or.inr hc)
  filter_upwards [eventually_ge_atTop k] with N hN a b w ha hb ha' hb'
  refine (lintegral_mono' (Measure.restrict_mono_ae (cover_layers w N)) le_rfl).trans ?_
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  let n := j+N
  have hn : k ≤ n := hN.trans (Nat.le_add_left _ _)
  refine (setLIntegral_mono' (layer_meas w n) (fun z hz => hk n hn ha hb ha' hb' hz)).trans ?_
  rw [setLIntegral_const]
  have hv := (measure_mono (show layer w n ⊆ cap w (exp (-(n:ℝ))) from fun _ h => h.2)).trans
    (cap_mass w _)
  refine (mul_le_mul_of_nonneg_left hv (zero_le _)).trans ?_
  rw [mul_right_comm, mul_right_comm (ENNReal.ofReal (exp _)) c,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one,one_mul]
theorem joined_thin {a : ℕ → ℝ} (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2))
    (m : ℕ) : thinGram a m := by
  obtain ⟨rate,hR,h⟩ := joined_cap m
  intro ε hε
  obtain ⟨N,hn,he⟩ := (h.and (hR.eventually (gt_mem_nhds hε))).exists
  refine ⟨N,?_⟩
  filter_upwards [ht.eventually (le_mem_nhds (show (2:ℝ)-1/64 < 2 by norm_num))] with i hi
  have hd : 2-a i ≤ 1/64 := by linarith
  have hf : (criticalScale (a i):ℝ≥0∞) * criticalScale (a i) ≠ ∞ := by finiteness
  rw [shellGram,← lintegral_const_mul' _ _ hf]
  refine le_trans (b := ∫⁻ _ : B, rate N ∂mCircle) ?_ (by simpa using he.le)
  apply lintegral_mono
  intro w
  dsimp only
  rw [← lintegral_const_mul' _ _ hf]
  exact hn w (hb i) (hb i) hd hd

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
