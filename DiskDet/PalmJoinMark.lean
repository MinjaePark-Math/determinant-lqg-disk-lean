import DiskDet.PalmCrossMargin

/-! ## PalmCrossMajorant -/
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
local instance bCountPalmCrossMajorant : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossMajorant : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossMajorant : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossMajorant : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def treeIntegral (n M k : ℕ) (a b L : ℝ) :=
  ∫ y, smooth (stages M) k (margin k (forkWall n a b L))
    (fun i => (tree n).val y i - (k:ℝ)^2/2 * 4) ∂treeLaw

theorem tree_estimate {n : ℕ} {w z : B} (h : z ∈ layer w n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2)
    (L : ℝ) (M : ℕ) {k : ℕ} (hk : 0 < k) :
    (Pstd).real (crossEvent a b L L w z) * exp (-penalty) ≤ treeIntegral n M k a b L := by
  let f := margin k (forkWall n a b L)
  refine le_trans ?_ (ensemble_compare (twoSample w z) (tree n) 4
    (tree_order n h.1.le) (tree_diag n w z) (stages M) k f)
  have hs := crossEvent_meas a b L L w z
  rw [← smul_eq_mul,← integral_indicator_const _ hs]
  apply integral_mono ((integrable_const _).indicator hs)
  · refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · have ht := (twoSample w z).meas
      have hh : Measurable (smooth (stages M) k f) := by unfold smooth charge;fun_prop
      exact (hh.comp ht).aestronglyMeasurable
    filter_upwards with x
    have ht := smooth_mem (stages M) k f ((twoSample w z).val x)
    exact (Real.norm_of_nonneg ht.1).le.trans ht.2
  intro x
  by_cases hx : x ∈ crossEvent a b L L w z
  · rw [indicator_of_mem hx]
    exact pass_lower M hk (fork_pass ha hb hc hd h.2 hx)
  rw [indicator_of_notMem hx]
  exact (smooth_mem _ _ _ _).1

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTwigs -/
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
local instance bCountPalmCrossTwigs : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTwigs : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTwigs : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTwigs : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def branchWeight (n M k : ℕ) (b : Twig → ℝ) (r : Bool) (p : Ω × Ω) (x : Ω) :=
  exp (-(∑ i ∈ Finset.range M,
    charge k b (fun j : Twig =>
      pathAt baseRay p.1 (min j.1 n) + pathAt baseRay p.2 2 +
        pathAt baseRay x (j.1 - n) - (k:ℝ)^2/2 * 4) (i,r)))

theorem origin {x : Ω} (hx : x ∉ exceptional) : pathAt baseRay x 0 = 0 := by
  have he : pt 0 baseRay = 0 := by simp [pt,radiusAt]
  unfold pathAt
  rw [he,obs_eq hx (by simp),field_zero]

theorem split_twigs (n M k : ℕ) (b : Twig → ℝ) (p : Ω × Ω) {x y : Ω}
    (hx : x ∉ exceptional) (hy : y ∉ exceptional) :
    smooth (stages M) k b (fun j => (tree n).val (p,x,y) j - (k:ℝ)^2/2 * 4) =
      branchWeight n M k b false p x * branchWeight n M k b true p y := by
  have h (i : ℕ) : (tree n).val (p,x,y) (i,false) =
      pathAt baseRay p.1 (min i n) + pathAt baseRay p.2 2 + pathAt baseRay x (i-n) := by
    change _ + (pathAt baseRay x (i-n) + pathAt baseRay y 0) = _
    rw [origin hy,add_zero]
    rfl
  have h' (i : ℕ) : (tree n).val (p,x,y) (i,true) =
      pathAt baseRay p.1 (min i n) + pathAt baseRay p.2 2 + pathAt baseRay y (i-n) := by
    change _ + (pathAt baseRay x 0 + pathAt baseRay y (i-n)) = _
    rw [origin hx,zero_add]
    rfl
  unfold smooth branchWeight
  rw [stages,Finset.sum_product,← exp_add,← neg_add,← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,charge,h,h',add_comm]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFubini -/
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
local instance bCountPalmCrossFubini : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFubini : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFubini : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFubini : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem tree_factor (n M k : ℕ) (a b L : ℝ) :
    treeIntegral n M k a b L =
      ∫ p, (∫ x, branchWeight n M k (margin k (forkWall n a b L)) false p x ∂Pstd) *
        (∫ y, branchWeight n M k (margin k (forkWall n a b L)) true p y ∂Pstd)
        ∂((Pstd).prod Pstd) := by
  let f := margin k (forkWall n a b L)
  let F := fun p => smooth (stages M) k f (fun j => (tree n).val p j - (k:ℝ)^2/2*4)
  have hi : Integrable F treeLaw := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · have ht := (tree n).meas
      have hh : Measurable (smooth (stages M) k f) := by unfold smooth charge;fun_prop
      exact (hh.comp (measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp ht).sub_const _)).aestronglyMeasurable
    filter_upwards with p
    have he := smooth_mem (stages M) k f (fun j => (tree n).val p j - (k:ℝ)^2/2*4)
    exact (Real.norm_of_nonneg he.1).le.trans he.2
  unfold treeLaw at hi
  refine (integral_prod F hi).trans ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular_ae,
    Measure.quasiMeasurePreserving_snd.ae regular_ae] with q hx hy
  exact split_twigs n M k f p hx hy

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossGentle -/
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
local instance bCountPalmCrossGentle : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossGentle : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossGentle : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossGentle : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
theorem gentle_charge_growth (m : ℕ) : chargeConst m ≤ exp ((m:ℝ)/32) * chargeConst 0 := by
  have he : constantRate (m+10) ≤ exp ((m:ℝ)/192)*constantRate 10 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp ((m:ℝ)/192))
      (show 0 ≤ constantRate 10 by unfold constantRate;positivity)
    refine le_trans ?_ hh
    unfold constantRate
    push_cast
    have h : (284:ℝ) ≤ exp 13 := by
      have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/4+1) (add_one_le_exp (13/4)) 4
      rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(13/4) = 13 by norm_num] at h₁
      exact le_trans (by norm_num) h₁
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
  have hf : (constantRate (m+10))^3 ≤ (exp ((m:ℝ)/192)*constantRate 10)^3 :=
    pow_le_pow_left₀ (by unfold constantRate;positivity) he _
  rw [mul_pow,← exp_nat_mul] at hf
  unfold chargeConst
  simp only [Nat.cast_zero,zero_add,add_zero]
  rw [show (m:ℝ)/32 = m/64 + (↑(3:ℕ):ℝ)*(m/192) by push_cast; ring,exp_add,mul_mul_mul_comm]
  apply mul_le_mul _ _ (by unfold constantRate;positivity) (by positivity)
  · rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [mul_add]
    exact add_le_add hf (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity)))

theorem gentle_early_charge (u : B) (m n : ℕ) :
    (expense u m n).toReal ≤ exp ((m:ℝ)/32) * (price 0 n * (1 + exp (-slack n) * exp 13)) := by
  have hh := (charge_bound u m n).trans
    (mul_le_mul_of_nonneg_left (add_le_add prob_le_one le_rfl) (zero_le _))
  have he := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (show 0 ≤ price m n by unfold price;positivity)] at he
  refine he.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold price
  rw [← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem gentle_price_envelope : ∃ f : ℕ → ℝ, Summable f ∧
    ∀ m n, (expense (firstGrid n) m n).toReal ≤ exp ((m:ℝ)/32) * f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp decay_all
  let f := fun n => if n < N then price 0 n * (1 + exp (-slack n)*exp 13)
      else chargeConst 0 * (n:ℝ)^(-19/16:ℝ)
  have hg : Summable (fun n : ℕ => chargeConst 0 * (n:ℝ)^(-19/16:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  have hs : Summable f := hg.congr_atTop (by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [f,not_lt.mpr hn])
  refine ⟨f,hs,fun m n => ?_⟩
  by_cases hn : n < N
  · unfold f
    rw [if_pos hn]
    exact gentle_early_charge _ _ _
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n (le_of_not_gt hn) m (firstGrid n))
  have hp : 0 ≤ chargeConst m := by unfold chargeConst constantRate; positivity
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  unfold f
  rw [if_neg hn,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right (gentle_charge_growth _) (by positivity))

theorem gentle_uniform_ray_cost : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ {d : ℝ}, 0 < d → d ≤ 1/64 →
    (rayRemainder m (-d)).toReal / d ≤ c * exp ((m:ℝ)/32) := by
  obtain ⟨f,hf,h⟩ := gentle_price_envelope
  refine ⟨|128 * (∑' n, f n)| + 1, by positivity,fun m d hd hh => ?_⟩
  rw [← rayStep_sum m hd hh]
  have hs : Summable (fun n => rayStep m n d) :=
    Summable.of_norm_bounded (rayExpense_sum m) (fun n => rate_bound _ _ _ hd hh)
  have he := hs.tsum_le_tsum (fun n => ((le_abs_self _).trans
    (rate_bound (firstGrid n) m n hd hh)).trans (mul_le_mul_of_nonneg_left (h m n) (by norm_num)))
    ((hf.mul_left (exp ((m:ℝ)/32))).mul_left 128)
  rw [tsum_mul_left,tsum_mul_left,mul_left_comm, mul_comm (exp _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le)

def bent (h d : ℝ) (i : ℕ) := h + d*i + slack i

theorem gentle_safe_remainder (w : B) (m : ℕ) {h : ℝ} (hh : h ≤ m) (d : ℝ) :
    Pstd (pathAt w ⁻¹' down (bent h d)) ≤ rayRemainder m (-d) := by
  have hm : Measurable (pathAt w) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [← rayMask_average m d w, ← lintegral_indicator_one (hm (down_meas _))]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ pathAt w ⁻¹' down (bent h d)
  · rw [indicator_of_mem hx,Pi.one_apply]
    change 1 ≤ permanent m (drift (-d) (pathAt w x))
    apply le_iInf
    intro n
    have hb : alive m (drift (-d) (pathAt w x)) n = 1 := by
      apply alive_full
      intro i _
      unfold fence drift
      linarith [slack_nonneg i,show pathAt w x i ≤ h + d*i + slack i from hx i]
    rw [hb,ENNReal.ofReal_one]
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem gentle_ray_linear : ∃ c : ℝ, 0 < c ∧ ∀ (w : B) {h d : ℝ}, 0 ≤ h → 0 < d → d ≤ 1/64 →
    Pstd (pathAt w ⁻¹' down (bent h d)) ≤ ENNReal.ofReal (d*c*exp (h/32)) := by
  obtain ⟨C,hC,hb⟩ := gentle_uniform_ray_cost
  refine ⟨C*exp (1/32),by positivity,fun w h d hh hd hd' => ?_⟩
  refine (gentle_safe_remainder w ⌈h⌉₊ (Nat.le_ceil h) d).trans ?_
  rw [← ENNReal.ofReal_toReal (rayRemainder_finite _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((div_le_iff₀ hd).mp (hb ⌈h⌉₊ hd hd')).trans ?_
  rw [show d*(C*exp (1/32))*exp (h/32) = C * exp ((h+1)/32) * d by
    rw [add_div,exp_add];ring]
  have hceil := Nat.ceil_lt_add_one hh
  gcongr

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLevel -/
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
local instance bCountPalmCrossLevel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLevel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLevel : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLevel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def branchFloor (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) (x : Ω) :=
  ⨅ M, ENNReal.ofReal (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x)

def height (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :=
  L + 13 + (2-a-b)*n - pathAt baseRay p.1 n - pathAt baseRay p.2 2 + slack n/4

theorem slack_subadd (n i : ℕ) : slack (n+i) ≤ slack n + slack i := by
  unfold slack
  rw [← mul_add,← log_mul (by positivity) (by positivity)]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact log_le_log (by positivity) (by nlinarith [show 0 ≤ (n:ℝ)*i by positivity])

theorem branch_level (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) (x : Ω) (l : ℕ)
    (hl : ENNReal.ofReal (exp (-(l:ℝ)-1)) < branchFloor n a b L r p x) :
    pathAt baseRay x ∈ down (bent (height n a b L p + l) (2 - if r then b else a)) := by
  intro i
  let f := fun j : Twig =>
    pathAt baseRay p.1 (min j.1 n) + pathAt baseRay p.2 2 +
      pathAt baseRay x (j.1 - n) - (↑(2:ℕ):ℝ)^2/2 * 4
  let g := fun j => charge 2 (margin 2 (forkWall n a b L)) f (j,r)
  have ht : ENNReal.ofReal (exp (-(l:ℝ)-1)) <
      ENNReal.ofReal (exp (-(∑ j ∈ Finset.range (n+i+1), g j))) :=
    hl.trans_le (iInf_le (fun M => ENNReal.ofReal
      (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x)) (n+i+1))
  have hs := exp_lt_exp.mp ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).mp ht)
  have hh : g (n+i) ≤ ∑ j ∈ Finset.range (n+i+1), g j :=
    Finset.single_le_sum (f := g) (fun _ _ => (exp_pos _).le) (Finset.mem_range.mpr (by omega))
  have he : g (n+i) < l+1 := by linarith
  unfold g charge at he
  have hhx := (add_one_le_exp _).trans_lt he
  clear he hh hs ht hl
  have he := hhx
  clear hhx
  simp only [f,margin,forkWall,trunkTime,min_eq_right (Nat.le_add_right n i),
    Nat.add_sub_cancel_left,Nat.cast_ofNat,Nat.cast_add] at he
  unfold bent height
  cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at he ⊢ <;>
    linarith [slack_subadd n i,slack_nonneg i,Nat.cast_nonneg (α := ℝ) l]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFloor -/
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
local instance bCountPalmCrossFloor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFloor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFloor : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFloor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem floor_point (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) (x : Ω) :
    branchFloor n a b L r p x ≤
      ∑' l : ℕ, ENNReal.ofReal (exp (-(l:ℝ))) *
        (pathAt baseRay ⁻¹' down (bent (height n a b L p + l) (2 - if r then b else a))).indicator
          (1 : Ω → ℝ≥0∞) x := by
  let v := branchFloor n a b L r p x
  have hv : v ≤ 1 := (iInf_le (fun M => ENNReal.ofReal
      (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x)) 0).trans (by simp [branchWeight])
  by_cases hz : v = 0
  · exact hz.le.trans (zero_le _)
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  have hp := ENNReal.toReal_pos hz hf
  have hu : v.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv
  let l := ⌊-log v.toReal⌋₊
  have h₁ : (l:ℝ) ≤ -log v.toReal := Nat.floor_le (neg_nonneg.mpr (log_nonpos hp.le hu))
  have h₂ : -log v.toReal < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : ENNReal.ofReal (exp (-(l:ℝ)-1)) < v := by
    rw [← ENNReal.ofReal_toReal hf]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr ((lt_log_iff_exp_lt hp).mp (by linarith))
  refine le_trans ?_ (ENNReal.le_tsum l)
  have hm : x ∈ pathAt baseRay ⁻¹' down (bent (height n a b L p + l) (2 - if r then b else a)) :=
    branch_level n a b L r p x l hg
  rw [indicator_of_mem hm,
    Pi.one_apply,mul_one]
  change v ≤ _
  rw [← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal ((log_le_iff_le_exp hp).mp (by linarith))

theorem bent_all : ∃ c : ℝ, 0 < c ∧ ∀ h : ℝ, ∀ {d : ℝ}, 0 < d → d ≤ 1/64 →
    Pstd (pathAt baseRay ⁻¹' down (bent h d)) ≤ ENNReal.ofReal (d*c*exp (h/32)) := by
  obtain ⟨C,hC,h⟩ := gentle_ray_linear
  refine ⟨C,hC,fun u d hd hd' => ?_⟩
  by_cases hu : 0 ≤ u
  · exact h _ hu hd hd'
  have he : Pstd (pathAt baseRay ⁻¹' down (bent u d)) = 0 := by
    apply measure_mono_null _ (ae_iff.mp regular_ae)
    intro x hy
    change ¬ x ∉ exceptional
    intro hx
    have hz : pathAt baseRay x 0 ≤ bent u d 0 := hy 0
    simp [bent,slack,origin hx] at hz
    exact hu hz
  rw [he]
  exact zero_le _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossBranchPrice -/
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
local instance bCountPalmCrossBranchPrice : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossBranchPrice : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossBranchPrice : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossBranchPrice : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem branch_price : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω),
    let d := 2 - if r then b else a
    0 < d → d ≤ 1/64 →
    (∫⁻ x, branchFloor n a b L r p x ∂Pstd) ≤
      ENNReal.ofReal (d*C*exp (height n a b L p/32)) := by
  obtain ⟨c,hc,h⟩ := bent_all
  let q := exp (-31/32)
  have hq : 0 < q := exp_pos _
  have ht := summable_geometric_of_lt_one hq.le (exp_lt_one_iff.mpr (by norm_num))
  have hpos : 0 < ∑' l : ℕ, q^l := ht.tsum_pos (fun _ => by positivity) 0 (by simp)
  refine ⟨c * ∑' l : ℕ, q^l,by positivity,?_⟩
  intro n a b L r p d hd hd'
  let H := height n a b L p
  let E := fun l : ℕ => pathAt baseRay ⁻¹' down (bent (H+l) d)
  have hE (l : ℕ) : MeasurableSet (E l) := by
    have hm : Measurable (pathAt baseRay) := measurable_pi_lambda _ fun _ => obs_meas _
    exact hm (down_meas _)
  let F := fun (l : ℕ) (x : Ω) => ENNReal.ofReal (exp (-(l:ℝ))) * (E l).indicator (1 : Ω → ℝ≥0∞) x
  have hF (l : ℕ) : Measurable (F l) :=
    measurable_const.mul (measurable_one.indicator (hE l))
  refine (lintegral_mono (g := fun x => ∑' l, F l x) (floor_point n a b L r p)).trans ?_
  rw [lintegral_tsum (fun l => (hF l).aemeasurable)]
  have hh : d * (c * ∑' l : ℕ, q^l) * exp (height n a b L p/32) =
      ∑' l : ℕ, d*c*exp (H/32)*q^l := by rw [tsum_mul_left]; unfold H; ring
  rw [hh,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ht.mul_left _)]
  refine ENNReal.tsum_le_tsum fun l => ?_
  unfold F
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one (hE l)]
  refine (mul_le_mul_of_nonneg_left (h (H+l) hd hd') (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold q
  rw [← exp_nat_mul, mul_left_comm,← exp_add,mul_assoc (d*c),← exp_add]
  exact le_of_eq (by ring_nf)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossSurvival -/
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
local instance bCountPalmCrossSurvival : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSurvival : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSurvival : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSurvival : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def massAt (n M : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) :=
  ∫⁻ x, ENNReal.ofReal (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x) ∂Pstd

def massEnd (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) :=
  ∫⁻ x, branchFloor n a b L r p x ∂Pstd

theorem twig_meas (n M k : ℕ) (b : Twig → ℝ) (r : Bool) :
    Measurable fun p : (Ω × Ω) × Ω => branchWeight n M k b r p.1 p.2 := by
  have hm (i : ℕ) : Measurable fun x => pathAt baseRay x i := obs_meas _
  unfold branchWeight charge
  apply Measurable.exp
  apply Measurable.neg
  apply Finset.measurable_fun_sum
  intro i _
  dsimp
  exact (measurable_const.mul (((((hm _).comp measurable_fst.fst).add
    ((hm _).comp measurable_fst.snd)).add ((hm _).comp measurable_snd)).sub_const _ |>.sub_const _)
    |>.sub_const _).exp

theorem massAt_meas (n M : ℕ) (a b L : ℝ) (r : Bool) : Measurable (massAt n M a b L r) :=
  Measurable.lintegral_prod_right (twig_meas n M _ _ r).ennreal_ofReal

theorem massAt_le (n M : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) : massAt n M a b L r p ≤ 1 := by
  refine le_trans (lintegral_mono (g := fun _ => 1) fun x => ?_) (by simp)
  exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => (exp_pos _).le)))

theorem massEnd_le (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) : massEnd n a b L r p ≤ 1 := by
  refine le_trans ?_ (massAt_le n 0 a b L r p)
  exact lintegral_mono fun x => iInf_le (fun M => ENNReal.ofReal
    (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x)) 0

theorem mass_limit (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) :
    Tendsto (fun M => massAt n M a b L r p) atTop (𝓝 (massEnd n a b L r p)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun M => ((twig_meas n M 2 (margin 2 (forkWall n a b L)) r).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal)
    (fun M => ae_of_all _ fun x => ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => (exp_pos _).le)))) (by simp)
  filter_upwards with x
  apply tendsto_atTop_iInf
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  exact neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun _ _ _ => (exp_pos _).le))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossEnd -/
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
local instance bCountPalmCrossEnd : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossEnd : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossEnd : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossEnd : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem real_to_mass {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : U → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)).le
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact zero_le _

theorem finite_tree (n M : ℕ) (a b L : ℝ) :
    ENNReal.ofReal (treeIntegral n M 2 a b L) ≤
      ∫⁻ p, massAt n M a b L false p * massAt n M a b L true p ∂((Pstd).prod Pstd) := by
  let F := fun r p x => branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x
  have hp (r p x) : 0 ≤ F r p x := (exp_pos _).le
  have h (r p) : 0 ≤ ∫ x, F r p x ∂Pstd := integral_nonneg (hp r p)
  rw [tree_factor]
  refine (real_to_mass _ _ (fun p => mul_nonneg (h false p) (h true p))).trans ?_
  apply lintegral_mono
  intro p
  dsimp only
  rw [ENNReal.ofReal_mul (h false p)]
  exact mul_le_mul (real_to_mass _ _ (hp false p)) (real_to_mass _ _ (hp true p)) (zero_le _) (zero_le _)

theorem end_tree {n : ℕ} {w z : B} (h : z ∈ layer w n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2) (L : ℝ) :
    Pstd (crossEvent a b L L w z) * ENNReal.ofReal (exp (-penalty)) ≤
      ∫⁻ p, massEnd n a b L false p * massEnd n a b L true p ∂((Pstd).prod Pstd) := by
  have ht : Tendsto (fun M => ∫⁻ p, massAt n M a b L false p * massAt n M a b L true p
      ∂((Pstd).prod Pstd)) atTop (𝓝 (∫⁻ p, massEnd n a b L false p * massEnd n a b L true p
      ∂((Pstd).prod Pstd))) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun M => (massAt_meas n M a b L false).mul (massAt_meas n M a b L true))
      (fun M => ae_of_all _ fun p => (mul_le_mul (massAt_le n M a b L false p) (massAt_le n M a b L true p) (zero_le _) (zero_le _)).trans (by simp))
      (by simp)
    filter_upwards with p
    have hf (r) := ne_top_of_le_ne_top ENNReal.one_ne_top (massEnd_le n a b L r p)
    exact ENNReal.Tendsto.mul (mass_limit n a b L false p) (Or.inr (hf true))
      (mass_limit n a b L true p) (Or.inr (hf false))
  apply ge_of_tendsto ht
  filter_upwards with M
  refine le_trans ?_ (finite_tree n M a b L)
  have hy := ENNReal.ofReal_le_ofReal (tree_estimate h ha hb hc hd L M (by decide : 0 < 2))
  rwa [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal] at hy

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTrunk -/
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
local instance bCountPalmCrossTrunk : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTrunk : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTrunk : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTrunk : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def trunkTax (a b L : ℝ) (p : Ω × Ω) (i : ℕ) :=
  exp (4 * (pathAt baseRay p.1 i + pathAt baseRay p.2 2 - 8 -
    (L+4+(2-a-b)*i+slack i/4)) - 2) / 2

def trunkPass (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :=
  ENNReal.ofReal (exp (-(∑ i ∈ Finset.range (n+1), trunkTax a b L p i)))

theorem keep_trunk (n M : ℕ) (hm : n < M) (a b L : ℝ) (r : Bool) (p : Ω × Ω)
    {x : Ω} (hx : x ∉ exceptional) :
    ENNReal.ofReal (branchWeight n M 2 (margin 2 (forkWall n a b L)) r p x) ≤
      trunkPass n a b L p * ENNReal.ofReal
        (branchWeight n M 2 (margin 2 (forkWall n a b (L+1))) r p x) := by
  let f := fun j : Twig => pathAt baseRay p.1 (min j.1 n) + pathAt baseRay p.2 2 +
      pathAt baseRay x (j.1-n) - (↑(2:ℕ):ℝ)^2/2 * 4
  let g := fun u i => charge 2 (margin 2 (forkWall n a b u)) f (i,r)
  have hp (i) : g (L+1) i ≤ g L i / 2 := by
    have he : g (L+1) i = g L i * exp (-4) := by
      unfold g charge margin forkWall
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rw [he,exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
      (by linarith [add_one_le_exp (4:ℝ)])
  have hq (i : ℕ) (hi : i ∈ Finset.range (n+1)) : trunkTax a b L p i = g L i / 2 := by
    have hij : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp only [trunkTax,g,charge,margin,forkWall,f,trunkTime,min_eq_left hij,
      Nat.sub_eq_zero_of_le hij,origin hx,Nat.cast_ofNat]
    cases r <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring_nf
  have hs : ∑ i ∈ Finset.range (n+1), trunkTax a b L p i ≤ ∑ i ∈ Finset.range M, g L i / 2 := by
    rw [Finset.sum_congr rfl hq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      (fun i _ _ => div_nonneg (exp_pos _).le (by norm_num))
  have ht := add_le_add hs (Finset.sum_le_sum (s := Finset.range M) fun i _ => hp i)
  rw [← Finset.sum_add_distrib] at ht
  simp only [add_halves] at ht
  unfold trunkPass branchWeight
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← neg_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg ht))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossPaid -/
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
local instance bCountPalmCrossPaid : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossPaid : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossPaid : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossPaid : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem end_trunk (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω) :
    massEnd n a b L r p ≤ trunkPass n a b L p * massEnd n a b (L+1) r p := by
  have hf : trunkPass n a b L p ≠ ∞ := ENNReal.ofReal_ne_top
  refine le_of_tendsto_of_tendsto (mass_limit n a b L r p)
    (ENNReal.Tendsto.const_mul (mass_limit n a b (L+1) r p) (Or.inr hf)) ?_
  filter_upwards [eventually_gt_atTop n] with M hM
  unfold massAt
  rw [← lintegral_const_mul' _ _ hf]
  apply lintegral_mono_ae
  filter_upwards [regular_ae] with x hx
  exact keep_trunk n M hM a b L r p hx

def trunkBill (C : ℝ) (n : ℕ) (a b L : ℝ) (p : Ω × Ω) :=
  ENNReal.ofReal (1/2) * (trunkPass n a b L p *
    ENNReal.ofReal (C * exp (height n a b (L+1) p / 32)))

theorem paid_branch : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (a b L : ℝ) (r : Bool) (p : Ω × Ω),
    let u := if r then b else a
    u < 2 → 2-u ≤ 1/64 →
    (criticalScale u:ℝ≥0∞) * massEnd n a b L r p ≤ trunkBill C n a b L p := by
  obtain ⟨C,hC,h⟩ := branch_price
  refine ⟨C,hC,?_⟩
  intro n a b L r p u hu hu'
  have hh := h n a b (L+1) r p (sub_pos.mpr hu) hu'
  refine (mul_le_mul_of_nonneg_left ((end_trunk n a b L r p).trans
    (mul_le_mul_of_nonneg_left hh (zero_le _))) (zero_le (criticalScale u:ℝ≥0∞))).trans ?_
  change _ * (_ * ENNReal.ofReal ((2-u)*C*exp _)) ≤ _
  rw [mul_assoc (2-u),ENNReal.ofReal_mul (sub_pos.mpr hu).le,
    mul_left_comm (trunkPass _ _ _ _ _) (ENNReal.ofReal (2-u)),← mul_assoc,scale_cancel hu]
  exact le_rfl

theorem scaled_tree : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {w z : B}, z ∈ layer w n → ∀ {a b : ℝ},
    a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 → ∀ L : ℝ,
    ((criticalScale a:ℝ≥0∞) * criticalScale b) *
      (Pstd (crossEvent a b L L w z) * ENNReal.ofReal (exp (-penalty))) ≤
        ∫⁻ p, (trunkBill C n a b L p)^2 ∂((Pstd).prod Pstd) := by
  obtain ⟨C,hC,h⟩ := paid_branch
  refine ⟨C,hC,?_⟩
  intro n w z hz a b ha hb ha' hb' L
  have ht := end_tree hz (by linarith : 0 ≤ a) ha.le (by linarith : 0 ≤ b) hb.le L
  refine (mul_le_mul_of_nonneg_left ht (zero_le _)).trans ?_
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro p
  dsimp only
  rw [mul_mul_mul_comm,sq]
  exact mul_le_mul (h n a b L false p ha ha') (h n a b L true p hb hb') (zero_le _) (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinMark -/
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
local instance bCountPalmJoinMark : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinMark : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinMark : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinMark : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def markedWall (n : ℕ) (b : Twig → ℝ) (i : Twig) :=
  margin 2 b i - if i = (n,false) then log (1 + exp (slack n)) / 4 else 0

theorem marked_charge (n : ℕ) (b y : Twig → ℝ) (i : Twig) :
    charge 2 (markedWall n b) y i = charge 2 (margin 2 b) y i +
      if i = (n,false) then charge 2 b y (n,false) else 0 := by
  by_cases hi : i = (n,false)
  · subst i
    simp only [charge,markedWall,if_true,margin,Nat.cast_ofNat]
    have h (z : ℝ) : exp (4 * (z - slack n / 4 + log (1+exp (slack n))/4) - 2) =
        exp (4*(z-slack n/4)-2) + exp (4*z-2) := by
      rw [show 4 * (z - slack n / 4 + log (1+exp (slack n))/4) - 2 =
        (4*(z-slack n/4)-2)+log (1+exp (slack n)) by ring,exp_add,exp_log (by positivity),
        mul_add,mul_one,← exp_add]
      ring_nf
    convert h (y (n,false) - b (n,false)) using 1 <;> ring_nf
  simp [charge,markedWall,hi]

theorem mark_split (n M : ℕ) (hm : n < M) (b y : Twig → ℝ) :
    smooth (stages M) 2 (markedWall n b) y =
      exp (-charge 2 b y (n,false)) * smooth (stages M) 2 (margin 2 b) y := by
  have hi : (n,false) ∈ stages M := by simp [stages,hm]
  unfold smooth
  simp_rw [marked_charge]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ (n,false),if_pos hi,
    neg_add,exp_add,mul_comm]

theorem mark_pass (n M : ℕ) (hm : n < M) {b y : Twig → ℝ} (h : ∀ i, y i ≤ b i) :
    exp (-1-penalty) ≤ smooth (stages M) 2 (markedWall n b) y := by
  rw [mark_split n M hm,sub_eq_add_neg,exp_add]
  refine mul_le_mul ?_ (pass_lower M (by decide : 0 < 2) h) (exp_pos _).le (exp_pos _).le
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply exp_le_one_iff.mpr
  push_cast
  linarith [h (n,false)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
