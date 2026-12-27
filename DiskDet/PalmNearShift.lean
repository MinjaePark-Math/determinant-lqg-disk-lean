import DiskDet.PalmSharpBalance
import DiskDet.PalmRestoredLaw
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! ## PalmSharpContact -/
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
local instance bCountPalmSharpContact : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpContact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpContact : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpContact : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem end_error (u : B) (n : ℕ) :
    Pstd {x | slack n < |radialError u n n x|} ≤ errorRate n := by
  obtain ⟨t,ht,hs⟩ := diff_sum u (le_refl n)
  have hl : (Pstd).map (fun x => 2 * radialError u n n x) = gaussianReal 0 (4*t).toNNReal := by
    apply read_law (v := fun i => 2 * diffMode u n n i)
    · exact (hs.mul_left 4).congr_fun (fun _ => by ring)
    filter_upwards [obs_hasSum (pt_lt n u)] with x hx
    have h := (hx.sub (mask_observe (cutSet n n) (terminal u n) x)).mul_left 2
    exact h.congr_fun fun _ => by simp only [diffMode]; ring
  refine (measure_mono ?_).trans (gauss_error (by linarith : 4*t ≤ 26) hl n)
  intro x hx
  simp only [mem_setOf_eq,tolerance,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_lt_mul_of_pos_left hx two_pos

def closeWall (m n : ℕ) := atWall m n ∩ {y | y n ≤ 2*slack n + m + 10}

theorem closeWall_le (u : B) (m n : ℕ) :
    Pstd (readAt u ⁻¹' closeWall m n) ≤ Pstd (walkTest u (m+10) n) +
      (totalRate n + (totalRate n + errorRate n)) := by
  let E := {x | slack n < |radialError u n n x|}
  have hi : readAt u ⁻¹' closeWall m n ⊆ walkTest u (m+10) n ∪
      (errorSet (angleError u) n ∪ (errorSet (radialError u n) n ∪ E)) := by
    intro x hx
    by_cases hb : x ∈ errorSet (angleError u) n ∪ (errorSet (radialError u n) n ∪ E)
    · exact Or.inr hb
    rw [mem_union,mem_union,not_or,not_or] at hb
    have ha (i : ℕ) (hi : i ≤ n) := abs_le.mp (outside_error hb.1 hi)
    have hr := abs_le.mp (show |radialError u n n x| ≤ slack n from not_lt.mp hb.2.2)
    have hg : slack n + m + 4 < obs (nearProbe u n) x := hx.1.1
    have hu : obs (nearProbe u n) x ≤ 2*slack n + m + 10 := hx.2
    have ht : |walk u n n x| ≤ ceilingAt (m+10) n := by
      have hj := ha n le_rfl
      unfold angleError tolerance at hj
      unfold radialError at hr
      unfold ceilingAt tolerance
      push_cast
      rw [abs_le]
      constructor <;> linarith [slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
    refine Or.inl ⟨ht,fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|h
    · exact (abs_le.mp ht).2
    have h₁ := ha i hi
    have h₂ := abs_le.mp (outside_error hb.2.1 hi)
    have h₃ : obs (nearProbe u i) x ≤ slack i + m + 4 + 6 := hx.1.2 i h
    unfold angleError at h₁
    unfold radialError at h₂
    unfold ceilingAt
    push_cast
    linarith [slack_mono hi]
  exact (measure_mono hi).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add (angle_error u n)
      ((measure_union_le _ _).trans (add_le_add (radial_error _ _) (end_error u n)))))))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpJump -/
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
local instance bCountPalmSharpJump : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpJump : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpJump : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpJump : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def stepRead (n : ℕ) (y : Ω) := y n - if n = 0 then 0 else y (n-1)

theorem step_mgf (u : B) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (exp (stepRead n (readAt u x))) ∂Pstd) ≤ ENNReal.ofReal (exp 13) := by
  let X := fun x => stepRead n (readAt u x)
  have hx : ∃ t : ℝ, t ≤ 26 ∧ (Pstd).map X = gaussianReal 0 t.toNNReal := by
    cases n with
    | zero =>
      simp only [X,stepRead,if_true,sub_zero,readAt]
      refine ⟨_,?_,read_law (v := fun i => mode i (nearProbe u 0))
        ((mode_covariance (nearProbe_lt u 0) (nearProbe_lt u 0)).congr_fun
          (fun i => sq _)) (obs_hasSum (nearProbe_lt u 0))⟩
      rw [near_diag]; norm_num
    | succ n =>
      simp only [X,stepRead,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,readAt]
      refine ⟨_,?_,obs_sub_law (nearProbe_lt u (n+1)) (nearProbe_lt u n)⟩
      rw [near_diag,near_diag,kernel_symm (nearProbe u n) _]
      push_cast
      linarith [(abs_le.mp (pair_grid u (Nat.le_succ n))).1]
  obtain ⟨t,ht,he⟩ := hx
  have hm : mgf X Pstd 1 = exp ((t.toNNReal:ℝ)/2) := by
    simpa only [one_pow,one_mul,mul_one,zero_mul,zero_add] using mgf_gaussianReal he (t := 1)
  have hi : Integrable (fun x => exp (1 * X x)) Pstd := mgf_pos_iff.mp (hm.symm ▸ exp_pos _)
  simp only [one_mul] at hi
  simp only [mgf,one_mul] at hm
  have hl : (t.toNNReal:ℝ) ≤ 26 := by rw [Real.coe_toNNReal']; exact max_le ht (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le),hm]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

def price (m n : ℕ) := exp ((2*slack n + m + 10)/64)

theorem pay_bound (m n : ℕ) (y : Ω) :
    wallCost m n y ≤ ENNReal.ofReal (price m n) * ((closeWall m n).indicator 1 y +
      ENNReal.ofReal (exp (-slack n)) * ENNReal.ofReal (exp (stepRead n y))) := by
  unfold wallCost
  by_cases h : y ∈ atWall m n
  · rw [indicator_of_mem h,mul_add]
    by_cases he : y n ≤ 2*slack n + m + 10
    · rw [indicator_of_mem (show y ∈ closeWall m n from ⟨h,he⟩),Pi.one_apply,mul_one]
      exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))
    refine le_add_left ?_
    have ht : y n - stepRead n y ≤ slack n + m + 10 := by
      unfold stepRead
      split
      · linarith [slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
      · have hb := h.2 (n-1) (by omega)
        unfold fence at hb
        linarith [slack_mono (Nat.sub_le n 1)]
    unfold price
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  · rw [indicator_of_notMem h]; exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpPrice -/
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
local instance bCountPalmSharpPrice : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpPrice : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpPrice : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpPrice : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem charge_bound (u : B) (m n : ℕ) :
    expense u m n ≤ ENNReal.ofReal (price m n) *
      (Pstd (readAt u ⁻¹' closeWall m n) + ENNReal.ofReal (exp (-slack n)) * ENNReal.ofReal (exp 13)) := by
  have hm : MeasurableSet (readAt u ⁻¹' closeWall m n) :=
    readAt_meas u ((wall_meas m n).inter (measurableSet_le (measurable_pi_apply n) measurable_const))
  have hi (x : Ω) : (closeWall m n).indicator (1 : Ω → ℝ≥0∞) (readAt u x) =
      (readAt u ⁻¹' closeWall m n).indicator 1 x := by
    by_cases h : readAt u x ∈ closeWall m n
    · rw [indicator_of_mem h,indicator_of_mem (mem_preimage.mpr h)];rfl
    rw [indicator_of_notMem h,indicator_of_notMem (mt mem_preimage.mp h)]
  refine (lintegral_mono (μ := Pstd) (fun x => pay_bound m n (readAt u x))).trans ?_
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (measurable_one.indicator hm),lintegral_indicator_one hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact step_mgf u n

theorem error_strong (n : ℕ) :
    totalRate n ≤ ENNReal.ofReal (2 * exp 13 * exp (-slack n)) := by
  have h : (n:ℝ)+1 ≤ exp (slack n) := by
    rw [slack,two_mul,exp_add,exp_log (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  unfold totalRate errorRate tolerance
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * exp (13 - 2*slack n))).trans ?_
  rw [mul_left_comm,← exp_add,mul_assoc 2,← exp_add]
  exact le_of_eq (by ring_nf)

theorem price_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    price m n ≤ exp ((4*log 2 + m + 10)/64) * (n:ℝ)^(1/16:ℝ) := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_le_log (by positivity : 0 < (n:ℝ)+1) (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [log_mul (by norm_num) (by positivity)] at hl
  rw [price,slack,rpow_def_of_pos (by positivity : 0 < (n:ℝ)),← exp_add]
  apply exp_le_exp.mpr
  linarith

theorem slack_power {n : ℕ} (hn : 1 ≤ n) :
    exp (-slack n) ≤ (n:ℝ)^(-5/4:ℝ) := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [rpow_def_of_pos (by positivity : 0 < (n:ℝ)),slack]
  apply exp_le_exp.mpr
  linarith [log_nonneg hp, log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ (n:ℝ)+1)]

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpDecay -/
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
local instance bCountPalmSharpDecay : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDecay : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDecay : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDecay : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def chargeConst (m : ℕ) := exp ((4*log 2 + m + 10)/64) *
  (constantRate (m+10)^3 + 7 * exp 13)

theorem charge_decay (m : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ u : B,
    expense u m n ≤ ENNReal.ofReal (chargeConst m * (n:ℝ)^(-19/16:ℝ)) := by
  filter_upwards [eventual_cube (m+10),eventually_ge_atTop 1] with n h hn u
  have hp : 0 ≤ constantRate (m+10) := by unfold constantRate; positivity
  have ha := (closeWall_le u m n).trans (add_le_add (h u) (add_le_add (error_strong _)
    (add_le_add (error_strong _) (le_trans (b := totalRate n) (by
      unfold totalRate
      push_cast
      rw [add_mul,one_mul]
      exact le_add_left le_rfl) (error_strong _)))))
  have hb := slack_power hn
  have he := charge_bound u m n
  refine (he.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (price_le m hn)) (add_le_add ha le_rfl)
    (zero_le _) (zero_le _))).trans ?_
  rw [envelope,← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (-5/12:ℝ) * (↑(3:ℕ):ℝ) = -5/4 by norm_num]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (-19/16:ℝ) = 1/16 + (-5/4) by norm_num,rpow_add (by positivity : 0 < (n:ℝ))]
  unfold chargeConst
  have hc := mul_le_mul_of_nonneg_left hb (exp_pos 13).le
  rw [mul_mul_mul_comm (exp _) (_ + _) _ _]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem expenses (m : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : B, ∀ n : ℕ,
    (∑ i ∈ Finset.range n, expense u m i) ≤ C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (charge_decay m)
  let f := fun n : ℕ => if n < N then price m n * (1 + exp (-slack n) * exp 13) else 0
  let g := fun n : ℕ => chargeConst m * (n:ℝ)^(-19/16:ℝ)
  have hf : Summable f := (hasSum_sum_of_ne_finset_zero (s := Finset.range N)
    (f := f) (fun i hi => if_neg (mt Finset.mem_range.mpr hi))).summable
  have hg : Summable g := (Real.summable_nat_rpow.mpr
    (by norm_num : (-19/16:ℝ) < -1)).mul_left _
  refine ⟨∑' i, (ENNReal.ofReal (f i) + ENNReal.ofReal (g i)),?_,fun u n => ?_⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hf.tsum_ofReal_ne_top,hg.tsum_ofReal_ne_top⟩
  refine le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum (Finset.range n))
  intro i _
  by_cases hi : i < N
  · refine le_add_right ((charge_bound u m i).trans ?_)
    have hp : 0 ≤ price m i := (exp_pos _).le
    unfold f
    rw [if_pos hi, ENNReal.ofReal_mul hp, ENNReal.ofReal_add (by norm_num)
      (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (exp_pos _).le]
    gcongr
    exact prob_le_one
  exact le_add_left (hN i (not_lt.mp hi) u)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpDrift -/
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
local instance bCountPalmSharpDrift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDrift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDrift : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDrift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem late_wall (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, d/2 * (fence m n + 1) - d^2*n/4 ≤ log d := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hl := isLittleO_log_id_atTop.bound (by positivity : 0 < d/16)
  obtain ⟨n,hn,he⟩ := ((ht.eventually hl).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      ((d/2*((m:ℝ)+5) + d^2/16 - log d)/(d^2/8))))).exists
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by simp : 1 ≤ (n:ℝ)+1)),
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at hn
  rw [div_le_iff₀ (by positivity : 0 < d^2/8)] at he
  refine ⟨n,?_⟩
  unfold fence slack
  linarith [mul_le_mul_of_nonneg_left hn hd.le,show 0 ≤ d^2*n by positivity]

theorem drift_spent (u : B) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, residue u m d (n+1) ≤ ENNReal.ofReal d := by
  obtain ⟨n,hn⟩ := late_wall m hd
  refine ⟨n,?_⟩
  have he : (∫⁻ x, ENNReal.ofReal d * bias (-d) (nearProbe u n) x ∂Pstd) = ENNReal.ofReal d := by
    rw [lintegral_const_mul _ (bias_meas _ _),point_tilt_unit (nearProbe_lt _ _),mul_one]
  refine le_trans (lintegral_mono ?_) he.le
  intro x
  let y := drift d (readAt u x)
  change ENNReal.ofReal (alive m y (n+1)) ≤ ENNReal.ofReal d * bias (-d) (nearProbe u n) x
  by_cases h : 0 < alive m y (n+1)
  · have ht := alive_below h (Nat.lt_succ_self n)
    change obs (nearProbe u n) x + d*n < _ at ht
    refine (ENNReal.ofReal_le_one.mpr (alive_le m y (n+1))).trans ?_
    rw [bias,near_diag,HalfPlane.tilt,← ENNReal.ofReal_mul hd.le,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nth_rw 1 [← exp_log hd]
    rw [← exp_add,one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left ht.le hd.le]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt h)]
    exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpSurvival -/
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
local instance bCountPalmSharpSurvival : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpSurvival : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpSurvival : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpSurvival : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def survive (m : ℕ) (d : ℝ) := {y : Ω | ∀ j, y j ≤ fence m j + d*j}

theorem survive_meas (m : ℕ) (d : ℝ) : MeasurableSet (survive m d) := by
  simp only [survive,setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) measurable_const

theorem survival_linear (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : B, ∀ d : ℝ, 0 < d → d ≤ 1/64 →
      Pstd (readAt u ⁻¹' survive m d) ≤ ENNReal.ofReal d * C := by
  obtain ⟨C,hf,hc⟩ := expenses m
  refine ⟨1+ENNReal.ofReal 128*C,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩,fun u d hd hh => ?_⟩
  obtain ⟨n,hn⟩ := drift_spent u m hd
  have he : Pstd (readAt u ⁻¹' survive m d) ≤ residue u m (-d) (n+1) := by
    rw [← lintegral_indicator_one (readAt_meas u (survive_meas m d))]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ readAt u ⁻¹' survive m d
    · have ht (i : ℕ) (_ : i < n+1) : drift (-d) (readAt u x) i ≤ fence m i := by
        unfold drift
        linarith [show readAt u x i ≤ fence m i + d*i from h i]
      dsimp only
      rw [alive_full ht,ENNReal.ofReal_one,indicator_of_mem h]
      exact le_rfl
    rw [indicator_of_notMem h]
    exact zero_le _
  refine (he.trans (compare_residue u m hd.le hh _)).trans ?_
  rw [mul_add,mul_one,← mul_assoc,mul_comm (ENNReal.ofReal d),← ENNReal.ofReal_mul (by norm_num)]
  exact add_le_add hn (mul_le_mul_of_nonneg_left (hc u _) (zero_le _))

def goodRoot (m : ℕ) (d : ℝ) :=
  {p : B × Ω | (fun i => readNet p i) ∈ survive m d}

theorem goodRoot_meas (m : ℕ) (d : ℝ) : MeasurableSet (goodRoot m d) :=
  (measurable_pi_lambda _ readNet_meas) (survive_meas _ _)

theorem goodRoot_seen (m : ℕ) (d : ℝ) (x : Ω) (z : B) :
    netProbes.seen (x,z) ∈ goodRoot m d ↔ readAt z x ∈ survive m d := by
  simp only [goodRoot,mem_setOf_eq,readNet,Probes.seen,netProbes,Nat.unpair_pair]
  rfl

theorem goodRoot_clear {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {m : ℕ} {x : Ω} (hx : x ∈ goodGrid m) (z : B) :
    netProbes.cleared a 1 (x,z) ∈ goodRoot m (2-a) := by
  intro j
  have hh := passNet_clear ha hb.le (r_lt j).le le_rfl hx z
  exact hh j le_rfl

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCommonRead -/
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
local instance bCountPalmCommonRead : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCommonRead : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCommonRead : Nonempty B := ⟨unitMark⟩
local instance probPalmCommonRead : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change



/-! Decode the common Gaussian sequence on H⁻¹. This permits
a critical perimeter on Gaussian samples to be read on the observed field. -/
variable (A : SmoothBasis)

theorem common_coordinates (b : ℝ) :
    ∀ᵐ x ∂SequenceLaw.source 1, ∀ c : ℝ,
      coordinates A (common b c x) = ((0,Readout.scale (1/b) x),c) := by
  rw [TwoCharge.standard_source]
  filter_upwards [gaussian_field_ae] with x hx c
  have hs := hx.2.2.1.summable
  have h : Summable (fun j => Readout.scale (1/b) x j • planeMode j) := by
    simpa only [Readout.scale,smul_smul] using hs.const_smul (1/b)
  have hz : Tendsto (fun n => Readout.partialSum (bulk A.e) n (0 : Ω)) atTop
      (𝓝 (0 : H0)) := by simp [Readout.partialSum]
  have he : Readout.field id (bulk A.e) (0 : Ω) = 0 := hz.limUnder_eq
  have ht := coordinates_series A 0 _ c (by rw [he]; exact hz) h
  rw [he,zero_add] at ht
  have hw : Readout.field id harmonicImage x =
      Sobolev.observe (∑' j, x j • planeMode j) := Raw.harmonic_eq hs
  have heq : (∑' j, Readout.scale (1/b) x j • planeMode j) =
      (1/b) • (∑' j, x j • planeMode j) := by
    rw [← hs.tsum_const_smul]
    simp only [Readout.scale,smul_smul]
  rw [heq,map_smul] at ht
  rw [common,hw]
  exact ht

def decoder (b s : ℝ) (V : Ω → Perimeter) (w : H0) : Perimeter :=
  dilate (multiplier s (coordinates A w).2) (V (Readout.scale b (Raw.read A w)))

theorem decoder_meas (b s : ℝ) {V : Ω → Perimeter} (hv : Measurable V) :
    Measurable (decoder A b s V) := by
  have hm : Measurable (multiplier s) := by unfold multiplier; fun_prop
  have hs : Measurable (Readout.scale b) := by unfold Readout.scale; fun_prop
  exact dilation_cont.measurable.comp
    ((hm.comp (measurable_coordinates A).snd).prodMk (hv.comp (hs.comp (Raw.measurable_read A))))

theorem decoder_common {b : ℝ} (hb : 0 < b) (s : ℝ) (V : Ω → Perimeter) :
    ∀ᵐ x ∂SequenceLaw.source 1, ∀ c : ℝ, decoder A b s V (common b c x) =
      dilate (multiplier s c) (V x) := by
  filter_upwards [common_coordinates A b] with x hx c
  have he : Readout.scale b (Readout.scale (1/b) x) = x := by
    funext i
    simp only [Readout.scale,← mul_assoc,mul_one_div_cancel hb.ne',one_mul]
  simp only [decoder,Raw.read,hx,he]

theorem decoder_exact {b : ℝ} (hb : 0 < b) (s : ℝ) (V : Ω → Perimeter) :
    ∀ᵐ x ∂SequenceLaw.source 1, decoder A b s V (common b 0 x) = V x := by
  filter_upwards [decoder_common A hb s V] with x hx
  rw [hx,show multiplier s 0 = 1 by ext; simp [multiplier]]
  exact one_smul ℝ≥0 (finite (V x))

theorem decoder_shift {b : ℝ} (hb : 0 < b) (s : ℝ) (V : Ω → Perimeter) :
    ShiftLaw b s (decoder A b s V) := by
  intro c
  filter_upwards [decoder_common A hb s V,decoder_exact A hb s V] with x hx he
  rw [he,hx]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCriticalRead -/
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
local instance bCountPalmCriticalRead : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCriticalRead : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCriticalRead : Nonempty B := ⟨unitMark⟩
local instance probPalmCriticalRead : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change


/-! Work directly with the normalized radial chaos on standard coefficients.
No limiting decoder or shift identity is part of the convergence input. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def nearLength (x : Ω) : Perimeter :=
  dilate (criticalScale a) (pack (sub_limit ha hb x : Measure B))

theorem unshifted_chaos :
    ∀ᵐ x ∂Pstd, radialJ ha hb (common (boundaryCharge a) 0 x) =
      pack (sub_limit ha hb x : Measure B) := by
  filter_upwards [radialJ_common ha hb] with x hx
  apply length_injective
  rw [hx,pack_length,mul_zero,stretch,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_smul]

theorem nearLength_limit (A : SmoothBasis)
    {β : ℕ → ℝ} (hp : ∀ i, 0 < β i) (hs : ∀ i, β i < 2)
    {V : Ω → Perimeter}
    (h : CriticalLength.InProbability Pstd (fun i => nearLength (hp i) (hs i)) V) :
    CriticalLength.InProbability (SequenceLaw.source 1)
      (fun i y => dilate (criticalScale (β i))
        (radialJ (hp i) (hs i) (common (boundaryCharge (β i)) 0 y)))
      (fun y => decoder A 2 2 V (common 2 0 y)) := by
  have he := decoder_exact A two_pos 2 V
  rw [TwoCharge.standard_source] at he ⊢
  intro u hu
  obtain ⟨v,hv,hv'⟩ := h u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [he,hv',ae_all_iff.mpr (fun i => unshifted_chaos (hp i) (hs i))] with y hy ht heq
  simp_rw [hy,heq]
  exact ht

theorem critical_good (A : SmoothBasis) {V : Ω → Perimeter}
    (h : ∀ᵐ y ∂Pstd, finite (V y) ≠ 0 ∧ NoAtoms (finite (V y)).toMeasure) :
    ∀ᵐ y ∂SequenceLaw.source 1, finite (decoder A 2 2 V (common 2 0 y)) ≠ 0 ∧
      NoAtoms (finite (decoder A 2 2 V (common 2 0 y))).toMeasure := by
  have he := decoder_exact A two_pos 2 V
  rw [TwoCharge.standard_source] at he ⊢
  filter_upwards [he,h] with y hy hg
  rw [hy]
  exact hg

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearTests -/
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
local instance bCountPalmNearTests : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearTests : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearTests : Nonempty B := ⟨unitMark⟩
local instance probPalmNearTests : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open ModeChange ModeChange.TranslationTail
def direction (k : ℕ × ℕ) (i : ℕ) : ℝ := if i = 0 then k.1 else if i = 1 then k.2 else 0

def exponent (k : ℕ × ℕ) (z : B) : ℝ := (k.1:ℝ)*mode 0 z.val + (k.2:ℝ)*mode 1 z.val

theorem exponent_cont (k : ℕ × ℕ) : Continuous (exponent k) :=
  (continuous_const.mul ((continuous_mode 0).comp continuous_subtype_val)).add
    (continuous_const.mul ((continuous_mode 1).comp continuous_subtype_val))

theorem exponent_poly (k : ℕ × ℕ) (z : B) :
    poly 1 (direction k) z.val = exponent k z := by
  simp [poly,HarmonicEnergy.polynomial,Finset.sum_range_succ,direction,exponent]

def tiltFunction (k : ℕ × ℕ) (a : ℝ) : C(B,ℝ) :=
  ⟨fun z => Real.exp (a/2 * exponent k z),
    (continuous_const.mul (exponent_cont k)).rexp⟩

theorem tilt_cont (k : ℕ × ℕ) : Continuous (tiltFunction k) := by
  let f : C(ℝ × B,ℝ) := ⟨fun p => Real.exp (p.1/2 * exponent k p.2),
    ((continuous_fst.div_const _).mul ((exponent_cont k).comp continuous_snd)).rexp⟩
  exact f.curry.continuous

def characters : Submonoid C(B, ℝ) where
  carrier := Set.range (fun k => tiltFunction k 2)
  one_mem' := by
    refine ⟨(0,0),?_⟩
    ext z
    simp [tiltFunction,exponent]
  mul_mem' := by
    rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
    refine ⟨k+l,?_⟩
    ext z
    simp only [tiltFunction,ContinuousMap.coe_mk,ContinuousMap.mul_apply,← Real.exp_add,
      exponent, Prod.fst_add,Prod.snd_add,Nat.cast_add]
    congr 1
    ring

def laplaceAlg := Algebra.adjoin ℝ (characters : Set C(B,ℝ))

theorem char_mem (k : ℕ × ℕ) : tiltFunction k 2 ∈ laplaceAlg :=
  Algebra.subset_adjoin (show tiltFunction k 2 ∈ characters from ⟨k,rfl⟩)

theorem char_separates : laplaceAlg.SeparatesPoints := by
  intro x y h
  by_contra! he
  have hh (k : ℕ × ℕ) : exponent k x = exponent k y := by
    have e : tiltFunction k 2 x = tiltFunction k 2 y :=
      he _ ⟨_,char_mem k,rfl⟩
    simpa [tiltFunction] using e
  have hr := hh (1,0)
  have hi := hh (0,1)
  norm_num [exponent,mode] at hr hi
  exact h (Subtype.ext (Complex.ext hr hi))

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearDetermine -/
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
local instance bCountPalmNearDetermine : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearDetermine : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearDetermine : Nonempty B := ⟨unitMark⟩
local instance probPalmNearDetermine : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem laplace_induction {P : C(B,ℝ) → Prop}
    (hc : ∀ k, P (tiltFunction k 2)) (hz : P 0)
    (ha : ∀ f g, P f → P g → P (f+g)) (hs : ∀ c : ℝ, ∀ f, P f → P (c • f))
    {f : C(B,ℝ)} (hf : f ∈ laplaceAlg) : P f := by
  change f ∈ (Algebra.adjoin ℝ (characters : Set C(B,ℝ))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span,characters.closure_eq] at hf
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨k,rfl⟩ := h; exact hc k
  | zero => exact hz
  | add f g _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | smul c f _ h => exact hs _ _ h

theorem value_add (μ : FiniteMeasure B) (f g : C(B,ℝ)) :
    value μ (f+g) = value μ f + value μ g :=
  integral_add (int_test μ f) (int_test μ g)

theorem value_scale (μ : FiniteMeasure B) (c : ℝ) (f : C(B,ℝ)) :
    value μ (c • f) = c * value μ f :=
  integral_const_mul _ _

theorem laplace_unique {μ ν : FiniteMeasure B}
    (h : ∀ k, value μ (tiltFunction k 2) = value ν (tiltFunction k 2)) : μ = ν := by
  have hd : Dense (laplaceAlg : Set C(B,ℝ)) := by
    intro f
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      laplaceAlg char_separates f
  have hv (ρ : FiniteMeasure B) : Continuous (value ρ) := by
    refine (LipschitzWith.of_dist_le_mul (K := ρ.mass) ?_).continuous
    intro f g
    rw [mul_comm]
    exact stability ρ f g
  have he : value μ = value ν := by
    apply Continuous.ext_on hd (hv μ) (hv ν)
    intro f hf
    refine laplace_induction (P := fun g => value μ g = value ν g) h ?_ ?_ ?_ hf
    · simp [value]
    · intro f g h₁ h₂
      rw [value_add,value_add,h₁,h₂]
    · intro c g hh
      rw [value_scale,value_scale,hh]
  exact unique_tests (fun i => congrFun he _)

theorem laplace_exists {μ : ℕ → FiniteMeasure B}
    {b : ℝ} (hm : Tendsto (fun n => (μ n : Measure B).real Set.univ) atTop (𝓝 b))
    (ht : ∀ k, CauchySeq (fun n => value (μ n) (tiltFunction k 2))) :
    ∃ ρ : FiniteMeasure B, Tendsto μ atTop (𝓝 ρ) := by
  apply represent
  intro f
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  let L := |b|+1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    laplaceAlg char_separates f (ε/3/L) (by positivity)
  have hc : CauchySeq (fun n => value (μ n) g.val) := by
    refine laplace_induction (P := fun p => CauchySeq (fun n => value (μ n) p))
      ht ?_ ?_ ?_ g.property
    · simpa [value] using (cauchySeq_const (α := ℝ) (β := ℕ) (0 : ℝ))
    · intro f g h₁ h₂
      simp_rw [value_add]
      exact h₁.add h₂
    · intro c g h
      simp_rw [value_scale]
      obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete h
      exact (hz.const_mul c).cauchySeq
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.eventually
    (gt_mem_nhds (show b < L by unfold L; linarith [le_abs_self b])))
  have ha (i : ℕ) (hi : N ≤ i) : dist (value (μ i) g.val) (value (μ i) f) < ε/3 :=
    (stability _ _ _).trans_lt ((mul_le_mul_of_nonneg_left (hN i hi).le dist_nonneg).trans_lt
      ((lt_div_iff₀ hL).mp (by rw [dist_eq_norm]; exact hg)))
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
  refine ⟨max N M,fun i hi j hj => ?_⟩
  have h₁ := ha i ((le_max_left _ _).trans hi)
  rw [dist_comm] at h₁
  have h₂ := ha j ((le_max_left _ _).trans hj)
  have h₃ := hM i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  exact (dist_triangle4 _ (value (μ i) g.val) (value (μ j) g.val) _).trans_lt (by linarith)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearLaplace -/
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
local instance bCountPalmNearLaplace : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearLaplace : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearLaplace : Nonempty B := ⟨unitMark⟩
local instance probPalmNearLaplace : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def weightIntegral (μ : FiniteMeasure B) := (μ : Measure B).real Set.univ

theorem tilt_stability {μ : ℕ → FiniteMeasure B} {a : ℕ → ℝ} {b : ℝ}
    (hm : Tendsto (fun n => weightIntegral (μ n)) atTop (𝓝 b))
    (ha : Tendsto a atTop (𝓝 2)) (k : ℕ × ℕ) :
    Tendsto (fun n => value (μ n) (tiltFunction k 2) - value (μ n) (tiltFunction k (a n)))
      atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := tiltFunction k 2)).dist (((tilt_cont k).tendsto _).comp ha)
  rw [dist_self] at h
  have he := h.mul hm
  rw [zero_mul] at he
  apply squeeze_zero_norm _ he
  intro n
  rw [← dist_eq_norm]
  exact stability _ _ _

theorem laplace_limit {μ : ℕ → FiniteMeasure B} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 2))
    {y : ℕ × ℕ → ℝ} (ht : ∀ k, Tendsto (fun n => value (μ n) (tiltFunction k (a n)))
      atTop (𝓝 (y k))) :
    ∃ ρ : FiniteMeasure B, Tendsto μ atTop (𝓝 ρ) ∧ ∀ k, value ρ (tiltFunction k 2) = y k := by
  have he (n : ℕ) : value (μ n) (tiltFunction (0,0) (a n)) = weightIntegral (μ n) := by
    simp [value,tiltFunction,exponent,weightIntegral]
  have hm := ht (0,0)
  simp_rw [he] at hm
  have h (k) : Tendsto (fun n => value (μ n) (tiltFunction k 2)) atTop (𝓝 (y k)) := by
    simpa only [sub_add_cancel,zero_add] using (tilt_stability hm ha k).add (ht k)
  obtain ⟨ρ,hρ⟩ := laplace_exists hm (fun k => (h k).cauchySeq)
  refine ⟨ρ,hρ,fun k => ?_⟩
  exact tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ
    (BoundedContinuousFunction.mkOfCompact (tiltFunction k 2))) (h k)

def fromTests (y : ℕ × ℕ → ℝ) : FiniteMeasure B := by
  classical
  exact if h : ∃ ρ : FiniteMeasure B, ∀ k, value ρ (tiltFunction k 2) = y k then h.choose else 0

theorem fromTests_limit {μ : ℕ → FiniteMeasure B} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 2))
    {y : ℕ × ℕ → ℝ} (ht : ∀ k, Tendsto (fun n => value (μ n) (tiltFunction k (a n)))
      atTop (𝓝 (y k))) :
    Tendsto μ atTop (𝓝 (fromTests y)) ∧ ∀ k, value (fromTests y) (tiltFunction k 2) = y k := by
  obtain ⟨ρ,hρ,he⟩ := laplace_limit ha ht
  have h : ∃ ν : FiniteMeasure B, ∀ k, value ν (tiltFunction k 2) = y k := ⟨ρ,he⟩
  rw [fromTests,dif_pos h,laplace_unique (μ := h.choose) (ν := ρ)
    (fun k => (h.choose_spec k).trans (he k).symm)]
  exact ⟨hρ,he⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmNearShift -/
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
local instance bCountPalmNearShift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmNearShift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmNearShift : Nonempty B := ⟨unitMark⟩
local instance probPalmNearShift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open ModeChange ModeChange.Subcritical

def pushed (k : ℕ × ℕ) := Subcritical.shift 1 (direction k)

theorem pushed_meas (k : ℕ × ℕ) : Measurable (pushed k) := measurable_shift _ _

theorem pushed_ac (k : ℕ × ℕ) : (Pstd).map (pushed k) ≪ Pstd := by
  let v := fun j : ℕ => if j < 2*1 then direction k j else 0
  have h : Summable (fun j => v j ^ 2) := by
    apply (hasSum_sum_of_ne_finset_zero (s := Finset.range (2*1)) (f := fun j => v j ^ 2) ?_).summable
    intro j hj
    simp [v,mt Finset.mem_range.mpr hj]
  exact (CameronMartin.standard_shift_equivalent v h).1

theorem test_pushed {a : ℝ} (ha : 0 < a) (hb : a < 2) (k : ℕ × ℕ) :
    ∀ᵐ x ∂Pstd, (sub_limit ha hb (pushed k x)).mass =
      (sub_limit ha hb x).testAgainstNN (MarkedRadial.mulTest 1 a 1 (direction k) 1) := by
  have h := SubcriticalRadial.test_limit ha hb one_pos target_primitive 1 (direction k)
  rw [← standard_to_base] at h
  filter_upwards [ae_of_ae_map (measurable_affine _ _).aemeasurable h] with x hx
  have he : MarkedRadial.center 1 a (Subcritical.shift 1 (direction k) (affine 1 a x)) = pushed k x := by
    ext j
    simp [MarkedRadial.center,Subcritical.shift,affine,pushed]
    ring
  simpa only [he,MarkedRadial.left_inverse one_pos,mul_one,FiniteMeasure.testAgainstNN_one] using
    hx 1

theorem weight_as_test (μ : FiniteMeasure B) : weightIntegral μ = (μ.mass:ℝ) := rfl

theorem tilt_as_test (μ : FiniteMeasure B) (a : ℝ) (k : ℕ × ℕ) :
    value μ (tiltFunction k a) =
      ((μ.testAgainstNN (MarkedRadial.mulTest 1 a 1 (direction k) 1)):ℝ) := by
  have hh (z : B) : (MarkedRadial.mulTest 1 a 1 (direction k) 1 z : ℝ) =
      tiltFunction k a z := by
    change Real.exp (speed 1 a * TranslationTail.poly 1 (direction k) ((1:ℂ) * z.val)) = _
    rw [one_mul,exponent_poly,speed,mul_one]
    rfl
  have hp (z : B) : 0 ≤ tiltFunction k a z := (Real.exp_pos _).le
  unfold value
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp)
    (tiltFunction k a).continuous.aestronglyMeasurable]
  simp_rw [← hh,ENNReal.ofReal_coe_nnreal]
  rw [← FiniteMeasure.testAgainstNN_coe_eq,ENNReal.coe_toReal]

def scaledChaos {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) :=
  criticalScale a • sub_limit ha hb x

theorem scaled_meas {a : ℝ} (ha : 0 < a) (hb : a < 2) : Measurable (scaledChaos ha hb) := by
  suffices Measurable (fun x => (scaledChaos ha hb x : Measure B)) from this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h := (Measure.measurable_coe hs).comp
    (measurable_subtype_coe.comp (sub_measurable_limit ha hb))
  exact (measurable_const (a := (criticalScale a : ℝ≥0∞))).mul h

theorem shifted_mass {a : ℝ} (ha : 0 < a) (hb : a < 2) (k : ℕ × ℕ) :
    ∀ᵐ x ∂Pstd, weightIntegral (scaledChaos ha hb (pushed k x)) =
      value (scaledChaos ha hb x) (tiltFunction k a) := by
  filter_upwards [test_pushed ha hb k] with x hx
  rw [weight_as_test,tilt_as_test,scaledChaos,scaledChaos,← FiniteMeasure.testAgainstNN_one,
    FiniteMeasure.smul_testAgainstNN_apply,FiniteMeasure.smul_testAgainstNN_apply,
    FiniteMeasure.testAgainstNN_one,hx]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end
