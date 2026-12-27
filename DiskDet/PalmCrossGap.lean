import DiskDet.PalmCrossDouble

/-! ## PalmCrossOpposed -/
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
local instance bCountPalmCrossOpposed : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossOpposed : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossOpposed : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossOpposed : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X : S → I → ℝ} {Y : S → J → ℝ} {C : I → J → ℝ} {V : J → J → ℝ}

theorem tilt_sub (V U a y z : ℝ) :
    HalfPlane.tilt a (V+U) (y-z) = HalfPlane.tilt a V y * HalfPlane.tilt (-a) U z := by
  unfold HalfPlane.tilt
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem opposed_tilt {Z : S → ℝ} {u : ℝ} (hz : Measurable Z)
    (hu : tilts P (fun x (_ : J) => Z x) (fun x (_ : J) => Z x)
      (fun _ _ => u) (fun _ _ => u)) (hx : Measurable X) (hy : Measurable Y)
    (ht : tilts P X Y C V) :
    tilts (P.prod P) (fun p i => X p.1 i + Z p.2) (fun p j => Y p.1 j - Z p.2)
      (fun i j => C i j - u) (fun k j => V k j + u) := by
  intro j s H hh
  let G := fun q : (I → ℝ) × (J → ℝ) × (J → ℝ) =>
    H ((fun i => q.1 i + q.2.2 j),fun k => q.2.1 k - q.2.2 j)
  have hg : Measurable G := hh.comp (by fun_prop)
  simp only [tilt_sub]
  refine (double_tilt (measurable_pi_lambda _ fun _ => hz) hu hx hy ht j s (-s) hg).trans ?_
  refine lintegral_congr fun p => ?_
  unfold G
  congr 2 <;> funext i <;> ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossNoise -/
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
local instance bCountPalmCrossNoise : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossNoise : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossNoise : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossNoise : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def noisy (w : B) (v : ℂ) (s : ℝ) (p : Ω × Ω) (i : ℕ) := pathAt w p.1 i + s * obs v p.2

theorem noisy_meas (w : B) (v : ℂ) (s : ℝ) : Measurable (noisy w v s) :=
  measurable_pi_lambda _ fun _ => ((obs_meas _).comp measurable_fst).add
    (measurable_const.mul ((obs_meas _).comp measurable_snd))

theorem noisy_comparison (w z : B) {v : ℂ} (hv : ‖v‖ < 1)
    (hc : ∀ i j, K (pt i w) (pt j z) ≤ K v v) (f g : ℕ → ℝ) :
    ((Pstd).prod Pstd) (noisy w v 1 ⁻¹' down f ∩ noisy z v (-1) ⁻¹' down g) ≤
    ((Pstd).prod Pstd) (noisy w v 1 ⁻¹' down f) * ((Pstd).prod Pstd) (noisy z v (-1) ⁻¹' down g) := by
  have hm (u : B) : Measurable (pathAt u) := measurable_pi_lambda _ fun _ => obs_meas _
  have ht := opposed_tilt (obs_meas v) (obs_tilts (fun _ : ℕ => v) (fun _ : ℕ => v)
    (fun _ => hv) (fun _ => hv)) (hm w) (hm z)
    (obs_tilts (fun i => pt i w) (fun j => pt j z) (fun i => pt_lt i w) (fun j => pt_lt j z))
  have he : noisy w v 1 = fun p i => pathAt w p.1 i + obs v p.2 := by
    funext p i
    simp [noisy]
  have he' : noisy z v (-1) = fun p i => pathAt z p.1 i - obs v p.2 := by
    funext p i
    simp [noisy,sub_eq_add_neg]
  have hx := noisy_meas w v 1
  have hy := noisy_meas z v (-1)
  rw [he] at hx
  rw [he'] at hy
  rw [he,he']
  exact comparison hx hy (down_meas f)
    (fun j => ((obs_integrable (pt_lt j z)).comp_fst Pstd).sub ((obs_integrable hv).comp_snd Pstd))
    (down_lower f) ht (fun i j => sub_nonpos.mpr (hc i j)) g

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossGrowth -/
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
local instance bCountPalmCrossGrowth : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossGrowth : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossGrowth : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossGrowth : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
theorem cube_all : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ u : B,
    Pstd (walkTest u m n) ≤ envelope m n ^ 3 := by
  filter_upwards [eventually_ge_atTop 100,slack_eventually] with n hn hs m u
  have hp := ceiling_nonneg m n
  have h₁ := survival_envelope m (by omega) hs (by linarith : ceilingAt m n ≤ 2 * ceilingAt m n) hp
  have h₂ := survival_envelope m (by omega) hs le_rfl (by positivity : 0 ≤ 2*ceilingAt m n)
  have h₃ : smallRate n (ceilingAt m n) ≤ survivalRate n (ceilingAt m n) := by
    refine le_trans ?_ (le_add_right (le_refl _))
    unfold smallRate
    apply ENNReal.ofReal_le_ofReal
    have := tolerance_nonneg n
    gcongr
    linarith
  refine (three_factors u m hn).trans ?_
  rw [pow_succ',sq]
  exact mul_le_mul (h₃.trans h₁) (mul_le_mul h₁ h₂ (zero_le _) (zero_le _))
    (zero_le _) (zero_le _)

theorem decay_all : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ u : B,
    expense u m n ≤ ENNReal.ofReal (chargeConst m * (n:ℝ)^(-19/16:ℝ)) := by
  filter_upwards [cube_all,eventually_ge_atTop 1] with n h hn m u
  have hp : 0 ≤ constantRate (m+10) := by unfold constantRate; positivity
  have ha := (closeWall_le u m n).trans (add_le_add (h (m+10) u) (add_le_add (error_strong _)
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


theorem charge_growth (m : ℕ) : chargeConst m ≤ exp (4*m) * chargeConst 0 := by
  have he : constantRate (m+10) ≤ exp (m:ℝ)*constantRate 10 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (m:ℝ))
      (show 0 ≤ constantRate 10 by unfold constantRate;positivity)
    refine le_trans ?_ hh
    unfold constantRate
    push_cast
    nlinarith [show 0 ≤ (m:ℝ)*exp 13 by positivity]
  have hf : (constantRate (m+10))^3 ≤ (exp (m:ℝ)*constantRate 10)^3 :=
    pow_le_pow_left₀ (by unfold constantRate;positivity) he _
  rw [mul_pow,← exp_nat_mul] at hf
  unfold chargeConst
  simp only [Nat.cast_zero,zero_add,add_zero]
  rw [show (4:ℝ)*m = m + (↑(3:ℕ):ℝ)*m by push_cast; ring,exp_add,mul_mul_mul_comm]
  apply mul_le_mul _ _ (by unfold constantRate;positivity) (by positivity)
  · rw [← exp_add]
    apply exp_le_exp.mpr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [mul_add]
    exact add_le_add hf (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity)))

theorem early_charge (u : B) (m n : ℕ) :
    (expense u m n).toReal ≤ exp (4*m) * (price 0 n * (1 + exp (-slack n) * exp 13)) := by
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

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCost -/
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
local instance bCountPalmCrossCost : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCost : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCost : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCost : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem price_envelope : ∃ f : ℕ → ℝ, Summable f ∧
    ∀ m n, (expense (firstGrid n) m n).toReal ≤ exp (4*m) * f n := by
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
    exact early_charge _ _ _
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n (le_of_not_gt hn) m (firstGrid n))
  have hp : 0 ≤ chargeConst m := by unfold chargeConst constantRate; positivity
  rw [ENNReal.toReal_ofReal (by positivity)] at he
  unfold f
  rw [if_neg hn,← mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right (charge_growth _) (by positivity))

theorem uniform_ray_cost : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ {d : ℝ}, 0 < d → d ≤ 1/64 →
    (rayRemainder m (-d)).toReal / d ≤ c * exp (4*m) := by
  obtain ⟨f,hf,h⟩ := price_envelope
  refine ⟨|128 * (∑' n, f n)| + 1, by positivity,fun m d hd hh => ?_⟩
  rw [← rayStep_sum m hd hh]
  have hs : Summable (fun n => rayStep m n d) :=
    Summable.of_norm_bounded (rayExpense_sum m) (fun n => rate_bound _ _ _ hd hh)
  have he := hs.tsum_le_tsum (fun n => ((le_abs_self _).trans
    (rate_bound (firstGrid n) m n hd hh)).trans (mul_le_mul_of_nonneg_left (h m n) (by norm_num)))
    ((hf.mul_left (exp (4*m))).mul_left 128)
  rw [tsum_mul_left,tsum_mul_left,mul_left_comm, mul_comm (exp _)] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLinear -/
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
local instance bCountPalmCrossLinear : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLinear : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLinear : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLinear : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def line (h d : ℝ) (i : ℕ) := h + d*i

theorem safe_remainder (w : B) (m : ℕ) {h : ℝ} (hh : h ≤ m) (d : ℝ) :
    Pstd (pathAt w ⁻¹' down (line h d)) ≤ rayRemainder m (-d) := by
  have hm : Measurable (pathAt w) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [← rayMask_average m d w, ← lintegral_indicator_one (hm (down_meas _))]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ pathAt w ⁻¹' down (line h d)
  · rw [indicator_of_mem hx,Pi.one_apply]
    change 1 ≤ permanent m (drift (-d) (pathAt w x))
    apply le_iInf
    intro n
    have hb : alive m (drift (-d) (pathAt w x)) n = 1 := by
      apply alive_full
      intro i _
      unfold fence drift
      linarith [slack_nonneg i,show pathAt w x i ≤ h + d*i from hx i]
    rw [hb,ENNReal.ofReal_one]
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem ray_linear : ∃ c : ℝ, 0 < c ∧ ∀ (w : B) {h d : ℝ}, 0 ≤ h → 0 < d → d ≤ 1/64 →
    Pstd (pathAt w ⁻¹' down (line h d)) ≤ ENNReal.ofReal (d*c*exp (4*h)) := by
  obtain ⟨C,hC,hb⟩ := uniform_ray_cost
  refine ⟨C*exp 4,by positivity,fun w h d hh hd hd' => ?_⟩
  refine (safe_remainder w ⌈h⌉₊ (Nat.le_ceil h) d).trans ?_
  rw [← ENNReal.ofReal_toReal (rayRemainder_finite _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine ((div_le_iff₀ hd).mp (hb ⌈h⌉₊ hd hd')).trans ?_
  rw [show d*(C*exp 4)*exp (4*h) = C * exp (4*(h+1)) * d by
    rw [mul_add,mul_one,exp_add];ring]
  have hceil := Nat.ceil_lt_add_one hh
  gcongr

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossAverage -/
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
local instance bCountPalmCrossAverage : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossAverage : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossAverage : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossAverage : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem exp_mean {v : ℂ} (hv : ‖v‖ < 1) (s : ℝ) :
    (∫⁻ x, ENNReal.ofReal (exp (s * obs v x)) ∂Pstd) =
      ENNReal.ofReal (exp (s^2*K v v/2)) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (exp (s^2*K v v/2)) * bias (2*s) v x ∂Pstd := by
      apply lintegral_congr
      intro x
      rw [bias,HalfPlane.tilt,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 2
      ring
    _ = _ := by rw [lintegral_const_mul _ (bias_meas _ _),point_tilt_unit hv,mul_one]

theorem noise_price {v : ℂ} (hv : ‖v‖ < 1) (L s : ℝ) :
    ∃ costN : ℝ≥0∞, costN ≠ ∞ ∧
      ∀ (w : B) {d : ℝ}, 0 < d → d ≤ 1/64 →
      ((Pstd).prod Pstd) (noisy w v s ⁻¹' down (line L d)) ≤ ENNReal.ofReal d * costN := by
  obtain ⟨c,hc,h⟩ := ray_linear
  let F := fun x => ENNReal.ofReal (exp ((-4*s) * obs v x))
  have hm : Measurable F := (measurable_const.mul (obs_meas _)).exp.ennreal_ofReal
  refine ⟨ENNReal.ofReal c * (1 + ENNReal.ofReal (exp (4*L)) *
    ENNReal.ofReal (exp ((-4*s)^2*K v v/2))),by finiteness,?_⟩
  intro w d hd hd'
  rw [Measure.prod_apply_symm ((noisy_meas _ _ _) (down_meas _)),← exp_mean hv,
    ← lintegral_const_mul' _ F ENNReal.ofReal_ne_top]
  have he : (1:ℝ≥0∞) = ∫⁻ _ : Ω, (1:ℝ≥0∞) ∂Pstd := by simp
  rw [he,← lintegral_add_left measurable_const,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  refine (measure_mono ?_).trans ((h w (le_max_left 0 (L-s*obs v y)) hd hd').trans ?_)
  · intro x hx i
    have hh : pathAt w x i + s*obs v y ≤ L+d*i := hx i
    unfold line
    linarith [le_max_right (0:ℝ) (L-s*obs v y)]
  dsimp only [F]
  rw [ENNReal.ofReal_mul (mul_pos hd hc).le,ENNReal.ofReal_mul hd.le,mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rcases le_total (L-s*obs v y) 0 with hy|hy
  · rw [max_eq_left hy,mul_zero,exp_zero,ENNReal.ofReal_one]
    exact le_add_right le_rfl
  rw [max_eq_right hy,show 4*(L-s*obs v y)=4*L + -4*s*obs v y by ring]
  exact le_add_left le_rfl

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLines -/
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
local instance bCountPalmCrossLines : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLines : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLines : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLines : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem noise_band (v : ℂ) : ∃ q : ℕ, Pstd {x | |obs v x| ≤ (q:ℝ)} ≠ 0 := by
  by_contra! he
  have h : (⋃ q : ℕ, {x | |obs v x| ≤ (q:ℝ)}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_ge |obs v x|)
  have hh := measure_iUnion_null he
  rw [h,measure_univ] at hh
  exact one_ne_zero hh

theorem two_lines {v : ℂ} (hv : ‖v‖ < 1) (L : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ (w z : B), (∀ i j, K (pt i w) (pt j z) ≤ K v v) →
      ∀ {d e : ℝ}, 0 < d → d ≤ 1/64 → 0 < e → e ≤ 1/64 →
      Pstd (pathAt w ⁻¹' down (line L d) ∩ pathAt z ⁻¹' down (line L e)) ≤
      ENNReal.ofReal d * ENNReal.ofReal e * c := by
  obtain ⟨q,hq⟩ := noise_band v
  obtain ⟨c,hc,h⟩ := noise_price hv (L+q) 1
  obtain ⟨c',hc',h'⟩ := noise_price hv (L+q) (-1)
  let E := {x | |obs v x| ≤ (q:ℝ)}
  refine ⟨c*c'*(Pstd E)⁻¹,ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc')
    (ENNReal.inv_ne_top.mpr hq),?_⟩
  intro w z hk d e hd hd' he he'
  have hm := (noisy_comparison w z hv hk (line (L+q) d) (line (L+q) e)).trans
    (mul_le_mul' (h w hd hd') (h' z he he'))
  rw [mul_mul_mul_comm] at hm
  rw [← mul_assoc,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl hq)
    (Or.inl (measure_ne_top _ _)),← Measure.prod_prod]
  refine (measure_mono ?_).trans hm
  rintro ⟨x,y⟩ ⟨⟨hx,hz⟩,hy⟩
  have hh := abs_le.mp (show |obs v y| ≤ (q:ℝ) from hy)
  constructor
  · intro i
    change pathAt w x i + 1 * obs v y ≤ L+q+d*i
    linarith [show pathAt w x i ≤ L+d*i from hx i]
  · intro i
    change pathAt z x i + (-1) * obs v y ≤ L+q+e*i
    linarith [show pathAt z x i ≤ L+e*i from hz i]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossSeparated -/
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
local instance bCountPalmCrossSeparated : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSeparated : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSeparated : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSeparated : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem cross_floor (w z : B) (i : ℕ) : -2 ≤ K (pt i w) (ray 1 z) := by
  have hh := norm_sub_le (1:ℂ) (pt i w * conj (ray 1 z))
  rw [norm_one,norm_mul,Complex.norm_conj,ray,radial_norm zero_le_one,mul_one] at hh
  have hg := norm_sub_norm_le (1:ℂ) (pt i w * conj (ray 1 z))
  rw [norm_one,norm_mul,Complex.norm_conj,ray,radial_norm zero_le_one,mul_one] at hg
  have h := pt_lt i w
  unfold K ray
  linarith [log_le_sub_one_of_pos
    (show 0 < ‖1-pt i w * conj (((1:ℝ):ℂ)*z.val)‖ by linarith)]

theorem cross_lines {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2)
    (L : ℝ) (w z : B) :
    crossEvent a b L L w z ⊆
    pathAt w ⁻¹' down (line (L+2) (2-a)) ∩ pathAt z ⁻¹' down (line (L+2) (2-b)) := by
  intro x hx
  constructor
  · intro i
    have h := hx.1 i
    unfold crossPath at h
    unfold line
    nlinarith [mul_le_mul_of_nonneg_left (cross_floor w z i) hc,
      mul_le_mul_of_nonneg_left (root_lower i w) ha]
  · intro i
    have h := hx.2 i
    unfold crossPath at h
    unfold line
    nlinarith [mul_le_mul_of_nonneg_left (cross_floor z w i) ha,
      mul_le_mul_of_nonneg_left (root_lower i z) hc]

theorem cross_upper (N : ℕ) {w z : B} (h : w ≠ z)
    (hs : exp (-(N:ℝ)-1) ≤ ‖z.val-w.val‖) (i j : ℕ) :
    K (pt i w) (pt j z) ≤ K (pt (N+2) baseRay) (pt (N+2) baseRay) := by
  refine (ray_sep (r_nonneg j) i w z h.symm).trans ?_
  have he := log_le_log (exp_pos _) hs
  have hp := (exp_pos _).trans_le hs
  rw [log_exp] at he
  rw [log_div hp.ne' (by norm_num),pt_diag]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossBound -/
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
local instance bCountPalmCrossBound : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossBound : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossBound : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossBound : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def normalizedPair (m : ℕ) (a b : ℝ) (p : B × B) :=
  ((criticalScale a:ℝ≥0∞) * criticalScale b) * crossDensity a b m m p

theorem scale_cancel {a : ℝ} (ha : a < 2) :
    (criticalScale a:ℝ≥0∞) * ENNReal.ofReal (2-a) = ENNReal.ofReal (1/2) := by
  have h := sub_pos.mpr ha
  change ENNReal.ofReal (1/(2*(2-a))) * _ = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem separated_bound (m N : ℕ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ∀ {a b : ℝ} {w z : B}, a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 →
    z ∉ cap w (exp (-(N:ℝ))) → normalizedPair m a b (w,z) ≤ c := by
  obtain ⟨C,hC,h⟩ := two_lines (pt_lt (N+2) baseRay) ((m:ℝ)+2)
  refine ⟨(ENNReal.ofReal (1/2) * ENNReal.ofReal (1/2)) *
    (ENNReal.ofReal (exp (2*((N:ℝ)+1))) * C),by finiteness,?_⟩
  intro a b w z ha hb ha' hb' hz
  have hp : 0 ≤ a := by linarith
  have hq : 0 ≤ b := by linarith
  have hh : exp (-(N:ℝ)-1) < ‖z.val-w.val‖ :=
    lt_trans (exp_lt_exp.mpr (by linarith : -(N:ℝ)-1 < -N)) (lt_of_not_ge hz)
  have hne : w ≠ z := by
    intro he
    rw [he,sub_self,norm_zero] at hh
    exact (exp_pos _).not_gt hh
  have ht := (measure_mono (cross_lines hp ha.le hq hb.le m w z)).trans
    (h w z (cross_upper N hne hh.le) (sub_pos.mpr ha) ha' (sub_pos.mpr hb) hb')
  have hf := (factor_bound hp hq hh).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show a*b/2 ≤ 2 by nlinarith) (by positivity))))
  unfold normalizedPair crossDensity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul' hf ht) (zero_le _)).trans ?_
  rw [mul_left_comm (ENNReal.ofReal (exp _)) _ C,← mul_assoc,
    mul_mul_mul_comm (criticalScale a:ℝ≥0∞) _ _ _,scale_cancel ha,scale_cancel hb]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDensity -/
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
local instance bCountPalmCrossDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDensity : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem normalized_meas (m : ℕ) (a b : ℝ) : Measurable (normalizedPair m a b) := by
  let T := fun p : (B × B) × Ω => ((p.1.1,inserted a p.1.1 (inserted b p.1.2 (observe p.2))),p.1.2)
  have ho : Measurable observe := by
    unfold observe
    exact measurable_pi_lambda _ fun _ => obs_meas _
  have hi : Measurable (fun p : (B × B) × Ω => inserted b p.1.2 (observe p.2)) :=
    ((addRoot_meas b).comp (measurable_fst.snd.prodMk (ho.comp measurable_snd))).snd
  have ht : Measurable T :=
    (measurable_fst.fst.prodMk ((addRoot_meas a).comp
      (measurable_fst.fst.prodMk hi)).snd).prodMk measurable_fst.snd
  let F := fun p : (B × B) × Ω => testPair m m 1 (T p)
  have hf : Measurable F := (testPair_meas _ _ measurable_one).comp ht
  have he : Measurable (fun p : B × B => ∫⁻ x, F (p,x) ∂Pstd) :=
    Measurable.lintegral_prod_right' hf
  have eq (p : B × B) : (∫⁻ x, F (p,x) ∂Pstd) = Pstd (crossEvent a b m m p.1 p.2) := by
    simpa only [Pi.one_apply,one_mul] using testPair_shift a b m m 1 p.1 p.2
  simp_rw [eq] at he
  exact measurable_const.mul ((measurable_kernel _ _).ennreal_ofReal.mul he)

def farPart (m N : ℕ) (a b : ℝ) :=
  ({p : B × B | closePair N p}ᶜ).indicator (normalizedPair m a b)

theorem far_meas (m N : ℕ) (a b : ℝ) : Measurable (farPart m N a b) :=
  (normalized_meas m a b).indicator (close_meas N).compl

theorem far_bound (m N : ℕ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ∀ {a b : ℝ}, a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 →
    ∀ p, farPart m N a b p ≤ c := by
  obtain ⟨c,hc,h⟩ := separated_bound m N
  refine ⟨c,hc,fun {a b} ha hb hl hr p => ?_⟩
  unfold farPart
  by_cases he : p ∈ {p | closePair N p}ᶜ
  · rw [indicator_of_mem he]
    exact h ha hb hl hr he
  rw [indicator_of_notMem he]
  exact zero_le _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossSplit -/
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
local instance bCountPalmCrossSplit : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossSplit : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossSplit : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossSplit : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def awayGram (m N : ℕ) (a b : ℝ) :=
  ∫⁻ p, farPart m N a b p ∂mCircle.prod mCircle

theorem gram_split (m N : ℕ) (a b : ℝ) :
    gram m a b = shellGram m N a b + awayGram m N a b := by
  have hn := normalized_meas m a b
  have hc := (close_meas N)
  have he : gram m a b = ∫⁻ p, normalizedPair m a b p ∂mCircle.prod mCircle := by
    rw [lintegral_prod _ hn.aemeasurable]
    unfold normalizedPair gram
    have hf : (criticalScale a:ℝ≥0∞)*criticalScale b ≠ ∞ := by finiteness
    simp_rw [lintegral_const_mul' _ _ hf]
  rw [he,← lintegral_add_compl _ hc,awayGram,farPart,lintegral_indicator hc.compl]
  congr 1
  rw [← lintegral_indicator hc,lintegral_prod _ (hn.indicator hc).aemeasurable]
  have hf : (criticalScale a:ℝ≥0∞)*criticalScale b ≠ ∞ := by finiteness
  rw [shellGram,← lintegral_const_mul' _ _ hf]
  refine lintegral_congr fun w => ?_
  change (∫⁻ z, (cap w (exp (-(N:ℝ)))).indicator (fun u => normalizedPair m a b (w,u)) z
    ∂mCircle) = _
  rw [lintegral_indicator (cap_meas _ _)]
  exact lintegral_const_mul' _ _ hf

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossAway -/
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
local instance bCountPalmCrossAway : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossAway : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossAway : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossAway : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

def offLimit (m : ℕ) (a : ℕ → ℝ) :=
  ∃ F : B × B → ℝ≥0∞, ∀ᵐ p ∂mCircle.prod mCircle, p.1 ≠ p.2 →
    Tendsto (fun q : ℕ × ℕ => normalizedPair m (a q.1) (a q.2) p) atTop (𝓝 (F p))

include hb in
theorem away_limit (m N : ℕ) (ht : Tendsto a atTop (𝓝 2)) (ho : offLimit m a) :
    ∃ c : ℝ, Tendsto (fun q : ℕ × ℕ => (awayGram m N (a q.1) (a q.2)).toReal) atTop (𝓝 c) := by
  obtain ⟨F,hF⟩ := ho
  obtain ⟨C,hC,h⟩ := far_bound m N
  let G := ({p : B × B | closePair N p}ᶜ).indicator F
  let T := fun q : ℕ × ℕ => farPart m N (a q.1) (a q.2)
  have he : ∀ᶠ i in atTop, 2 - a i ≤ 1/64 := by
    filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (2:ℝ) - 1/64 < 2))] with i hi
    linarith
  have hm : ∀ᶠ q in atTop, ∀ᵐ p ∂mCircle.prod mCircle, T q p ≤ C := by
    rw [← prod_atTop_atTop_eq]
    filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually he] with q hl hr
    exact ae_of_all _ (h (hb _) (hb _) hl hr)
  have hf : (∫⁻ _ : B × B, C ∂mCircle.prod mCircle) ≠ ∞ := by simpa using hC
  have hl : ∀ᵐ p ∂mCircle.prod mCircle, Tendsto (fun q => T q p) atTop (𝓝 (G p)) := by
    filter_upwards [hF,offDiagonal mCircle] with p hp hne
    by_cases hh : p ∈ {p : B × B | closePair N p}ᶜ
    · simp only [T,G,farPart,indicator_of_mem hh]
      exact hp (Ne.symm hne)
    simp only [T,G,farPart,indicator_of_notMem hh]
    exact tendsto_const_nhds
  have hG : (∫⁻ p, G p ∂mCircle.prod mCircle) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (lintegral_mono_ae ?_)
    filter_upwards [hl] with p hp
    apply le_of_tendsto hp
    rw [← prod_atTop_atTop_eq]
    filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually he] with q h₁ h₂
    exact h (hb _) (hb _) h₁ h₂ _
  exact ⟨_, (ENNReal.tendsto_toReal hG).comp
    (tendsto_lintegral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun q => far_meas m N (a q.1) (a q.2)) hm hf hl)⟩

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossGap -/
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
local instance bCountPalmCrossGap : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossGap : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossGap : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossGap : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open scoped InnerProductSpace

theorem gram_parts (m N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b)
    (hd : b < 2) (h : 3 ≤ a+b) :
    (gram m a b).toReal = (shellGram m N a b).toReal + (awayGram m N a b).toReal := by
  have hf := gram_finite ha hb hc hd m h
  rw [gram_split m N] at hf ⊢
  exact ENNReal.toReal_add (ENNReal.add_ne_top.mp hf).1 (ENNReal.add_ne_top.mp hf).2

theorem wall_error (m N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 0 < b)
    (hd : b < 2) (h : 3 ≤ a+a) (k : 3 ≤ b+b) :
    ‖wallHilbert ha hb m - wallHilbert hc hd m‖^2 ≤
      (shellGram m N a a).toReal + (shellGram m N b b).toReal +
      ((awayGram m N a a).toReal - (awayGram m N a b).toReal -
      (awayGram m N b a).toReal + (awayGram m N b b).toReal) := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_sub_self,wall_inner _ _ _ _ m h h,
    wall_inner _ _ _ _ m h k,wall_inner _ _ _ _ m k h,wall_inner _ _ _ _ m k k,
    gram_parts m N ha hb ha hb h,gram_parts m N ha hb hc hd (by linarith),
    gram_parts m N hc hd ha hb (by linarith),gram_parts m N hc hd hc hd k]
  linarith [ENNReal.toReal_nonneg (a := shellGram m N a b),
    ENNReal.toReal_nonneg (a := shellGram m N b a)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
