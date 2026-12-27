import DiskDet.PalmOrbitBarrier

/-! ## PalmOrbitCut -/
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
local instance bCountPalmOrbitCut : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCut : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCut : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCut : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem strict_radius {i j : ℕ} (h : i < j) : radiusAt i < radiusAt j := by
  have ha : Real.exp (-(j:ℝ)) < Real.exp (-(i:ℝ)) := Real.exp_lt_exp.mpr
    (neg_lt_neg (Nat.cast_lt.mpr h))
  rw [← r_time,← r_time] at ha
  nlinarith [r_nonneg i,r_nonneg j]

/-- Frequencies already contributing at least half of their amplitude
at the reference radius. -/
def reached (n j i : ℕ) : Prop :=
  radiusAt (n+1) ^ (i/2+1) ≤ 2 * radiusAt j ^ (i/2+1)

theorem reached_finite {n j : ℕ} (h : j ≤ n) : Set.Finite {i | reached n j i} := by
  have hp := r_pos (Nat.succ_pos n)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (r_nonneg j) hp.le) ((div_lt_one hp).mpr (strict_radius (Nat.lt_succ_of_le h)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  apply (finite_lt_nat (2*N)).subset
  intro i hi
  change i < 2*N
  by_contra h'
  have ha := hN (i/2+1) (by omega)
  rw [div_pow,div_lt_iff₀ (pow_pos hp _)] at ha
  change radiusAt (n+1) ^ (i/2+1) ≤ 2 * radiusAt j ^ (i/2+1) at hi
  linarith

def cutSet (n j : ℕ) : Finset ℕ := (reached_finite (min_le_right j n)).toFinset

theorem cut_mem {n j : ℕ} (h : j ≤ n) (i : ℕ) : i ∈ cutSet n j ↔ reached n j i := by
  rw [cutSet,Set.Finite.mem_toFinset,mem_setOf_eq,min_eq_left h]

theorem cut_increasing (n : ℕ) : Monotone (cutSet n) := by
  intro j k h i hi
  rw [cutSet,Set.Finite.mem_toFinset] at hi ⊢
  exact le_trans hi (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (r_nonneg _) (r_mono (min_le_min_right n h)) _) two_pos.le)

theorem cut_zero (n : ℕ) : cutSet n 0 = ∅ := by
  ext i
  rw [cut_mem (Nat.zero_le _),reached]
  have h : radiusAt 0 = 0 := by simp [radiusAt]
  simp [h,pow_pos (r_pos (Nat.succ_pos n)) (i/2+1)]

theorem mode_pt (u : B) (i j : ℕ) :
    mode i (pt j u) = radiusAt j ^ (i/2+1) * mode i u.val := by
  unfold mode pt
  rw [mul_pow,← Complex.ofReal_pow]
  split <;> simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul] <;> ring

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitModes -/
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
local instance bCountPalmOrbitModes : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitModes : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitModes : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitModes : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def energyOn (s : Finset ℕ) (v : ℕ → ℝ) := ∑ i ∈ s, (v i)^2

def modeSum (s : Finset ℕ) (v : ℕ → ℝ) (x : Ω) := ∑ i ∈ s, x i * v i

def terminal (u : B) (n i : ℕ) := mode i (pt (n+1) u)
def walkV (u : B) (n j : ℕ) := energyOn (cutSet n j) (terminal u n)
def walk (u : B) (n j : ℕ) := modeSum (cutSet n j) (terminal u n)

def mask (s : Finset ℕ) (v : ℕ → ℝ) (i : ℕ) := if i ∈ s then v i else 0

theorem mask_energy (s : Finset ℕ) (v : ℕ → ℝ) :
    HasSum (fun i => (mask s v i)^2) (energyOn s v) := by
  have he : energyOn s v = ∑ i ∈ s, (mask s v i)^2 :=
    Finset.sum_congr rfl (fun i hi => by rw [mask,if_pos hi])
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => by simp [mask,hi])

theorem mask_observe (s : Finset ℕ) (v : ℕ → ℝ) (x : Ω) :
    HasSum (fun i => x i * mask s v i) (modeSum s v x) := by
  have he : modeSum s v x = ∑ i ∈ s, x i * mask s v i :=
    Finset.sum_congr rfl (fun i hi => by rw [mask,if_pos hi])
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => by simp [mask,hi])

theorem round_amplitude {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (t : ℝ) :
    let v := (if b ≤ 2*a then b*t else 0)
    (a*t-v)^2 ≤ a*t*(b*t)-a*t*(a*t) ∧
    |v^2-(a*t)^2| ≤ 3 * (a*t*(b*t)-a*t*(a*t)) := by
  dsimp
  have h : 0 ≤ a*(b-a) := mul_nonneg ha (sub_nonneg.mpr hb)
  split
  next h' =>
    have h₁ := mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hb)
    rw [abs_le]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg h₁ (sq_nonneg t),mul_nonneg h (sq_nonneg t)]
  next h' =>
    have h₁ := mul_nonneg (sub_nonneg.mpr (not_le.mp h').le) ha
    rw [abs_le]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg h₁ (sq_nonneg t),mul_nonneg h (sq_nonneg t),
      sq_nonneg (a*t)]

def diffMode (u : B) (n j i : ℕ) :=
  mode i (pt j u) - mask (cutSet n j) (terminal u n) i

def cross (u : B) (n j i : ℕ) :=
  mode i (pt j u) * terminal u n i - mode i (pt j u) * mode i (pt j u)

theorem compare_mode (u : B) {j n : ℕ} (h : j ≤ n) (i : ℕ) :
    (diffMode u n j i)^2 ≤ cross u n j i ∧
    |(mask (cutSet n j) (terminal u n) i)^2 - mode i (pt j u) * mode i (pt j u)| ≤
      3 * cross u n j i := by
  unfold diffMode cross mask terminal
  simp only [cut_mem h, reached, mode_pt,← sq]
  simpa only [← sq] using round_amplitude (pow_nonneg (r_nonneg j) (i/2+1))
    (pow_le_pow_left₀ (r_nonneg _) (r_mono (Nat.le_succ_of_le h)) _) (mode i u.val)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitVariance -/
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
local instance bCountPalmOrbitVariance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitVariance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitVariance : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitVariance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem cross_sum (u : B) (n j : ℕ) :
    HasSum (cross u n j) (K (pt j u) (pt (n+1) u) - 2*j) := by
  rw [← pt_diag j u]
  exact (mode_covariance (pt_lt j u) (pt_lt (n+1) u)).sub (mode_covariance (pt_lt j u) (pt_lt j u))

theorem cross_le (u : B) (n j : ℕ) :
    K (pt j u) (pt (n+1) u) - 2*j ≤ 4 := by
  rw [kernel_symm (pt (n+1) u) _]
  linarith [K_le_time (n+1) j u u]

theorem diff_sum (u : B) {j n : ℕ} (h : j ≤ n) :
    ∃ t : ℝ, t ≤ 4 ∧ HasSum (fun i => (diffMode u n j i)^2) t := by
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => (compare_mode u h i).1)
    (cross_sum u n j).summable
  exact ⟨_, (hasSum_le (fun i => (compare_mode u h i).1) hs.hasSum
    (cross_sum u n j)).trans (cross_le u n j), hs.hasSum⟩

theorem walk_variance (u : B) {j n : ℕ} (h : j ≤ n) : |walkV u n j - 2*j| ≤ 12 := by
  have hh := (mask_energy (cutSet n j) (terminal u n)).sub
    (mode_covariance (pt_lt j u) (pt_lt j u))
  rw [pt_diag] at hh
  have hk := (cross_sum u n j).mul_left 3
  have hle := hasSum_le (fun i => (abs_le.mp (compare_mode u h i).2).2) hh hk
  have hge := hasSum_le (fun i => (abs_le.mp (compare_mode u h i).2).1) hk.neg hh
  unfold walkV
  exact abs_le.mpr ⟨by linarith [cross_le u n j],by linarith [cross_le u n j]⟩

theorem energy_sub {s t : Finset ℕ} (h : s ⊆ t) (v : ℕ → ℝ) :
    energyOn (t \ s) v = energyOn t v - energyOn s v :=
  eq_sub_of_add_eq (Finset.sum_sdiff h)

theorem walk_increment (u : B) {j k n : ℕ} (hj : j ≤ k) (hk : k ≤ n) :
    |energyOn (cutSet n k \ cutSet n j) (terminal u n) - 2*((k:ℝ)-j)| ≤ 24 := by
  rw [energy_sub (cut_increasing n hj)]
  have h₁ := abs_le.mp (walk_variance u (hj.trans hk))
  have h₂ := abs_le.mp (walk_variance u hk)
  unfold walkV at *
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitWalkLaw -/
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
local instance bCountPalmOrbitWalkLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitWalkLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitWalkLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitWalkLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem read_law {v : ℕ → ℝ} {Y : Ω → ℝ} {a : ℝ}
    (hv : HasSum (fun j => v j ^ 2) a)
    (hY : ∀ᵐ x ∂Pstd, HasSum (fun j => x j * v j) (Y x)) :
    (Pstd).map Y = gaussianReal 0 a.toNNReal := by
  have hs : Summable (fun j => ‖v j‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.summable
  have he : Y =ᵐ[Pstd] Readout.field id v :=
    hY.mono (fun _ hx => hx.tendsto_sum_nat.limUnder_eq.symm)
  rw [Measure.map_congr he]
  have h := FullField.projected_standard v hs (ContinuousLinearMap.id ℝ ℝ)
  change ((Pstd).map (Readout.field id v)).map id =
    gaussianReal 0 ⟨∑' j, v j ^ 2, _⟩ at h
  rw [Measure.map_id] at h
  rw [h]
  congr 1
  apply NNReal.eq
  exact hv.tsum_eq.trans (Real.coe_toNNReal _ (hv.tsum_eq ▸ tsum_nonneg (fun j => sq_nonneg (v j)))).symm

theorem modeSum_law (s : Finset ℕ) (v : ℕ → ℝ) :
    (Pstd).map (modeSum s v) = gaussianReal 0 (energyOn s v).toNNReal :=
  read_law (mask_energy s v) (ae_of_all _ (mask_observe s v))

theorem modeSum_meas (s : Finset ℕ) (v : ℕ → ℝ) : Measurable (modeSum s v) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).mul_const _

theorem obs_hasSum {w : ℂ} (hw : ‖w‖ < 1) :
    ∀ᵐ x ∂Pstd, HasSum (fun i => x i * mode i w) (obs w x) := by
  filter_upwards [weighted_ae,regular_ae] with x hx hr
  rw [obs_eq hr hw]
  exact (field_locally hx).hasSum (mem_ball_zero_iff.mpr hw)

theorem walk_error_law (u : B) {j n : ℕ} (h : j ≤ n) :
    ∃ t : ℝ, t ≤ 4 ∧ (Pstd).map (fun x => obs (pt j u) x - walk u n j x) =
      gaussianReal 0 t.toNNReal := by
  obtain ⟨t,ht,hs⟩ := diff_sum u h
  refine ⟨t,ht,read_law hs ?_⟩
  filter_upwards [obs_hasSum (pt_lt j u)] with x hx
  simp only [diffMode, mul_sub]
  exact hx.sub (mask_observe _ _ _)

theorem obs_sub_law {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (Pstd).map (fun x => obs z x - obs w x) =
      gaussianReal 0 (K z z + K w w - 2*K z w).toNNReal := by
  apply read_law (v := fun i => mode i z - mode i w)
  · have he := ((mode_covariance hz hz).add (mode_covariance hw hw)).sub
      ((mode_covariance hz hw).mul_left 2)
    exact he.congr_fun fun _ => by ring
  filter_upwards [obs_hasSum hz,obs_hasSum hw] with x hx hy
  simp only [mul_sub]
  exact hx.sub hy

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitReflection -/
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
local instance bCountPalmOrbitReflection : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitReflection : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitReflection : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitReflection : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def flipOutside (s : Finset ℕ) (x : Ω) (i : ℕ) := if i ∈ s then x i else -x i

theorem flip_preserving (s : Finset ℕ) : MeasurePreserving (flipOutside s) Pstd Pstd := by
  let φ := fun i : ℕ => fun x : ℝ => if i ∈ s then x else -x
  have hm (i : ℕ) : Measurable (φ i) := by
    by_cases hi : i ∈ s
    · simpa [φ,hi] using (measurable_id (α := ℝ))
    · simpa [φ,hi] using (measurable_id (α := ℝ)).neg
  have hn (i : ℕ) : (gaussianReal 0 1).map (φ i) = gaussianReal 0 1 := by
    by_cases hi : i ∈ s
    · simp [φ,hi]
    · simp [φ,hi,gaussianReal_map_neg]
  refine ⟨measurable_pi_lambda _ (fun i => (hm i).comp (measurable_pi_apply i)),?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1) hm
  simp only [hn] at h
  exact h

theorem flip_before {s t : Finset ℕ} (h : s ⊆ t) (v : ℕ → ℝ) (x : Ω) :
    modeSum s v (flipOutside t x) = modeSum s v x :=
  Finset.sum_congr rfl fun i hi => by rw [flipOutside,if_pos (h hi)]

theorem flip_after {s t : Finset ℕ} (h : s ⊆ t) (v : ℕ → ℝ) (x : Ω) :
    modeSum t v (flipOutside s x) = 2 * modeSum s v x - modeSum t v x := by
  have ha : modeSum (t \ s) v (flipOutside s x) = -modeSum (t \ s) v x := by
    unfold modeSum
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by
      rw [flipOutside,if_neg (Finset.mem_sdiff.mp hi).2,neg_mul]
  have he (y : Ω) : modeSum (t \ s) v y + modeSum s v y = modeSum t v y :=
    Finset.sum_sdiff h
  rw [← he,ha,flip_before (Finset.Subset.refl s),← he x]
  ring

def stays (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (k : ℕ) (a : ℝ) :=
  {x : Ω | ∀ j ≤ k, modeSum (S j) v x ≤ a}

def firstUp (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (a : ℝ) (j : ℕ) :=
  {x : Ω | a < modeSum (S j) v x ∧ ∀ i < j, modeSum (S i) v x ≤ a}

theorem first_meas (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (a : ℝ) (j : ℕ) :
    MeasurableSet (firstUp S v a j) := by
  simp only [firstUp,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (modeSum_meas _ _)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (modeSum_meas _ _) measurable_const)

theorem first_unique {S : ℕ → Finset ℕ} {v : ℕ → ℝ} {a : ℝ} {j k : ℕ} {x : Ω}
    (hj : x ∈ firstUp S v a j) (hk : x ∈ firstUp S v a k) : j = k :=
  le_antisymm (le_of_not_gt fun h => hk.1.not_ge (hj.2 _ h))
    (le_of_not_gt fun h => hj.1.not_ge (hk.2 _ h))

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCrossing -/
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
local instance bCountPalmOrbitCrossing : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCrossing : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCrossing : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCrossing : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def returned (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (a : ℝ) (k : ℕ) (i : Fin (k+1)) :=
  firstUp S v a i.val ∩ {x | modeSum (S k) v x ≤ a}

theorem returned_meas (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (a : ℝ) (k : ℕ) (i : Fin (k+1)) :
    MeasurableSet (returned S v a k i) :=
  (first_meas _ _ _ _).inter (measurableSet_le (modeSum_meas _ _) measurable_const)

theorem crossing_compare {S : ℕ → Finset ℕ} {v : ℕ → ℝ} {a d : ℝ} {k : ℕ}
    (hs : S 0 = ∅) (hm : Monotone S) (ha : 0 ≤ a) (hd : 0 ≤ d) {J : Set Ω}
    (hj : ∀ x ∉ J, ∀ i < k, modeSum (S (i+1)) v x - modeSum (S i) v x ≤ d) :
    (Pstd).real {x | a+2*d < modeSum (S k) v x} ≤
      (Pstd).real (⋃ i, returned S v a k i) + (Pstd).real J := by
  classical
  let F := fun i : Fin (k+1) => flipOutside (S i.val) ⁻¹' returned S v a k i
  have hi : {x | a+2*d < modeSum (S k) v x} ⊆ (⋃ i, F i) ∪ J := by
    intro x hx
    change a+2*d < modeSum (S k) v x at hx
    by_cases h : x ∈ J
    · exact Or.inr h
    have he : ∃ i, a < modeSum (S i) v x := ⟨k,by linarith⟩
    let j := Nat.find he
    have hk : j ≤ k := Nat.find_min' he (by linarith : a < modeSum (S k) v x)
    have ht : a < modeSum (S j) v x := Nat.find_spec he
    have hp (i : ℕ) (hi : i < j) : modeSum (S i) v x ≤ a :=
      not_lt.mp (Nat.find_min he hi)
    have hu : modeSum (S j) v x ≤ a+d := by
      cases hg : j with
      | zero => simp only [hs,modeSum,Finset.sum_empty]; linarith
      | succ i =>
        have hl : i < j := by omega
        linarith [hj x h i (hl.trans_le hk),hp i hl]
    refine Or.inl (mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hk⟩,?_⟩)
    change flipOutside (S j) x ∈ returned S v a k _
    refine ⟨⟨?_,fun i hi => ?_⟩,?_⟩
    · rw [flip_before (Finset.Subset.refl (S j))]
      exact ht
    · rw [flip_before (hm (le_of_lt (show i < j from hi)))]
      exact hp i hi
    · change modeSum (S k) v (flipOutside (S j) x) ≤ a
      rw [flip_after (hm hk)]
      linarith
  refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
  have hD : Pairwise (fun i j => Disjoint (returned S v a k i) (returned S v a k j)) :=
    fun _ _ h => disjoint_left.mpr fun _ hx hy => h (Fin.ext (first_unique hx.1 hy.1))
  rw [measureReal_iUnion_fintype hD (returned_meas _ _ _ _)]
  refine (measureReal_iUnion_fintype_le F).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((flip_preserving (S i.val)).measureReal_preimage
    (returned_meas S v a k i).nullMeasurableSet).le

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitSurvival -/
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
local instance bCountPalmOrbitSurvival : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitSurvival : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitSurvival : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitSurvival : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Reflection after the first crossing costs only paths with a large
one-step increment. The terminal interval remains centered. -/
theorem survival_compare {S : ℕ → Finset ℕ} {v : ℕ → ℝ} {a d : ℝ} {k : ℕ}
    (hs : S 0 = ∅) (hm : Monotone S) (ha : 0 ≤ a) (hd : 0 ≤ d) {J : Set Ω}
    (hj : ∀ x ∉ J, ∀ i < k, modeSum (S (i+1)) v x - modeSum (S i) v x ≤ d) :
    Pstd (stays S v k a) ≤ Pstd {x | |modeSum (S k) v x| ≤ a+2*d} + Pstd J := by
  let F := ⋃ i, returned S v a k i
  let H := {x | a+2*d < modeSum (S k) v x}
  let L := {x | |modeSum (S k) v x| ≤ a+2*d}
  have he (x : Ω) : modeSum (S k) v (flipOutside ∅ x) = -modeSum (S k) v x := by
    rw [flip_after (Finset.empty_subset (S k))]
    simp [modeSum]
  have hF : MeasurableSet F := MeasurableSet.iUnion (returned_meas _ _ _ _)
  have hi : Disjoint (stays S v k a) F := by
    apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact hi.1.1.not_ge (hx i (Nat.le_of_lt_succ i.isLt))
  have hu : stays S v k a ∪ F ⊆ L ∪ flipOutside ∅ ⁻¹' H := by
    intro x hx
    have ht : modeSum (S k) v x ≤ a := by
      rcases hx with h|h
      · exact h k le_rfl
      obtain ⟨_,hi⟩ := mem_iUnion.mp h
      exact hi.2
    by_cases hl : x ∈ L
    · exact Or.inl hl
    change ¬ |modeSum (S k) v x| ≤ a+2*d at hl
    refine Or.inr (show a+2*d < modeSum (S k) v (flipOutside ∅ x) from ?_)
    rw [he]
    rw [abs_le,not_and_or] at hl
    rcases hl with h|h <;> linarith
  have ht := (measureReal_mono (μ := Pstd) hu).trans (measureReal_union_le _ _)
  have hmH : MeasurableSet H := measurableSet_lt measurable_const (modeSum_meas _ _)
  rw [measureReal_union hi hF,(flip_preserving ∅).measureReal_preimage hmH.nullMeasurableSet] at ht
  have hb : (Pstd).real H ≤ (Pstd).real F + (Pstd).real J :=
    crossing_compare hs hm ha hd hj
  have ha' : (Pstd).real (stays S v k a) ≤ (Pstd).real L + (Pstd).real J := by linarith
  have hz := ENNReal.ofReal_le_ofReal ha'
  rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,ofReal_measureReal,
    ofReal_measureReal,ofReal_measureReal] at hz
  exact hz

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitSmallBall -/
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
local instance bCountPalmOrbitSmallBall : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitSmallBall : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitSmallBall : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitSmallBall : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def smallRate (n : ℕ) (b : ℝ) := ENNReal.ofReal (2*b / √(n:ℝ))

theorem normal_interval {t : ℝ} {n : ℕ} (hn : 0 < n) (ht : (n:ℝ)/4 ≤ t)
    {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    gaussianReal 0 t.toNNReal {x | |x + c| ≤ b} ≤ smallRate n b := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hi : {x | |x+c| ≤ b} = Icc (-b-c) (b-c) := by
    ext x
    simp only [mem_setOf_eq,abs_le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have h : (n:ℝ) ≤ 2 * π * t := by
    nlinarith [Real.pi_gt_three]
  rw [hi,gaussianReal_apply _ (Real.toNNReal_pos.mpr hp).ne']
  calc
    _ ≤ ∫⁻ _ in Icc (-b-c) (b-c), ENNReal.ofReal (√(n:ℝ))⁻¹ := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal,coe_toNNReal _ hp.le]
      exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
        (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt h))
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Icc,show b-c-(-b-c) = 2*b by ring,
        mul_comm,← ENNReal.ofReal_mul (by positivity),smallRate,div_eq_mul_inv]

theorem mode_interval {s : Finset ℕ} {v : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (ht : (n:ℝ)/4 ≤ energyOn s v) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    Pstd {x | |modeSum s v x + c| ≤ b} ≤ smallRate n b := by
  have h := normal_interval hn ht hb c
  rw [← modeSum_law,Measure.map_apply (modeSum_meas s v)
    (show MeasurableSet {x : ℝ | |x+c| ≤ b} from measurableSet_le (measurable_id.add_const c).abs measurable_const)] at h
  exact h

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitTail -/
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
local instance bCountPalmOrbitTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitTail : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

def tolerance (n : ℕ) := 2 * slack n
def errorRate (n : ℕ) := ENNReal.ofReal (exp (13 - tolerance n)) + ENNReal.ofReal (exp (13 - tolerance n))

theorem gauss_error {X : Ω → ℝ} {t : ℝ} (ht : t ≤ 26)
    (h : (Pstd).map X = gaussianReal 0 t.toNNReal) (n : ℕ) :
    Pstd {x | tolerance n < |X x|} ≤ errorRate n := by
  have hi (a : ℝ) : Integrable (fun x => exp (a * X x)) Pstd :=
    mgf_pos_iff.mp (by rw [mgf_gaussianReal h]; positivity)
  have ht' : (t.toNNReal:ℝ) ≤ 26 := by
    rw [Real.coe_toNNReal']; exact max_le ht (by norm_num)
  have hp := measure_ge_le_exp_mul_mgf (tolerance n) zero_le_one (hi 1)
  have hn := measure_le_le_exp_mul_mgf (-tolerance n) (by norm_num : (-1:ℝ) ≤ 0) (hi (-1))
  rw [mgf_gaussianReal h, ← exp_add] at hp hn
  have hu : Pstd {x | tolerance n < |X x|} ≤ Pstd {x | tolerance n ≤ X x} +
      Pstd {x | X x ≤ -tolerance n} := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    change tolerance n < |X x| at hx
    change tolerance n ≤ X x ∨ X x ≤ -tolerance n
    rw [abs_eq_max_neg,lt_max_iff] at hx
    rcases hx with ha|ha
    · exact Or.inl ha.le
    · exact Or.inr (by linarith)
  refine hu.trans (add_le_add ?_ ?_)
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hp.trans (exp_le_exp.mpr (by linarith)))
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hn.trans (exp_le_exp.mpr (by linarith)))

theorem error_summable : (∑' n : ℕ, (↑(n+1) : ℝ≥0∞) * errorRate n) ≠ ∞ := by
  have hs := (slack_sum.mul_left (exp 13)).tsum_ofReal_ne_top
  have he (n : ℕ) : (↑(n+1) : ℝ≥0∞) * ENNReal.ofReal (exp (13 - tolerance n)) ≤
      ENNReal.ofReal (exp 13 * exp (-slack n)) := by
    have h : (n:ℝ)+1 ≤ exp (slack n) := by
      rw [slack,two_mul,exp_add,exp_log (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,tolerance]
    exact exp_le_exp.mpr (by linarith)
  have h := ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum he)
  simp only [errorRate,mul_add,ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨h,h⟩

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCenter -/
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
local instance bCountPalmOrbitCenter : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCenter : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCenter : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCenter : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Classical in
def diskAction (z : ℂ) (g : Triple) : ℂ := if z ∈ D then normalize target g z else z

theorem diskAction_meas : Measurable (Function.uncurry diskAction) := by
  let S : Set (ℂ × Triple) := Prod.fst ⁻¹' D
  refine measurable_of_restrict_of_restrict_compl
    (show MeasurableSet S from measurable_fst measurableSet_ball) ?_ ?_
  · have h : Continuous (fun x : S => normalize target x.val.2 x.val.1) :=
      continuous_eval continuous_const continuous_subtype_val.snd continuous_subtype_val.fst
        (fun x => (mem_ball_zero_iff.mp x.property).le)
    convert h.measurable using 1
    funext x
    exact (if_pos (show x.val.1 ∈ D from x.property))
  · convert (show Measurable (fun x : ↥(Sᶜ) => x.val.1) from
      measurable_subtype_coe.fst) using 1
    funext x
    exact (if_neg (show x.val.1 ∉ D from x.property))

theorem diskAction_inv (z : ℂ) (g : Triple) :
    diskAction (diskAction z g) (pre target target g) = z := by
  by_cases hz : z ∈ D
  · have he := auto_map target g hz
    have h1 : diskAction z g = normalize target g z := if_pos hz
    rw [h1,diskAction,if_pos he,normalize_back g (mem_ball_zero_iff.mp he).le,
      normalize_inverse target g (mem_ball_zero_iff.mp hz).le]
  · simp [diskAction,hz]

theorem disk_slice {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {φ : X → G → X} (hc : Measurable (Function.uncurry φ)) (g : G) :
    Measurable (fun x => φ x g) := hc.comp (measurable_id.prodMk measurable_const)

theorem area_preserved (g : Triple) :
    MeasurePreserving (fun z => diskAction z g) hypArea hypArea := by
  have hm : Measurable (fun z => diskAction z g) := disk_slice diskAction_meas g
  refine ⟨hm,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf hm, area_change g f hf,
    hypArea,lintegral_withDensity_eq_lintegral_mul _ area_meas (show Measurable (fun z => f (diskAction z g)) from hf.comp hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact congrArg (fun u => areaWeight z * f u) (show diskAction z g = normalize target g z from if_pos hz)

def centerMass (f : ℂ → ℝ≥0∞) :=
  ∫⁻ g, f (centerPoint g) ∂imageHaar target

theorem diskAction_orbit {f : ℂ → ℝ≥0∞} (hf : Measurable f) {z : ℂ} (hz : z ∈ D) :
    orbit (imageHaar target) diskAction f z = centerMass f := by
  obtain ⟨k,hk,_⟩ := exchange target (mem_ball_zero_iff.mp hz)
  refine Eq.trans ?_ ((right_preserving target k).lintegral_comp
    (show Measurable (fun g => f (centerPoint g)) from hf.comp center_cont.measurable))
  apply lintegral_congr
  intro g
  rw [diskAction,if_pos hz,centerPoint,← compose target g target k (by simp [Inside]),hk]

theorem hyp_inside : ∀ᵐ z ∂hypArea, z ∈ D :=
  (withDensity_absolutelyContinuous (volume.restrict D) areaWeight).ae_le (ae_restrict_mem measurableSet_ball)

theorem orbit_balance {f h : ℂ → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h) :
    (∫⁻ z, h z ∂hypArea) * centerMass f = (∫⁻ z, f z ∂hypArea) * centerMass h := by
  rw [← lintegral_mul_const _ hh, ← lintegral_mul_const _ hf]
  refine Eq.trans ?_ ((orbit_pair diskAction_meas (pre_invariant target)
    diskAction_inv area_preserved hf hh).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [hyp_inside] with z hz
    rw [diskAction_orbit hf hz]
  · apply lintegral_congr_ae
    filter_upwards [hyp_inside] with z hz
    rw [diskAction_orbit hh hz]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCompact -/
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
local instance bCountPalmOrbitCompact : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCompact : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCompact : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open CriticalLocalization

def shiftChart (x : D) : Triple :=
  (translation target (mem_ball_zero_iff.mp x.property)).choose

theorem shiftChart_apply (x : D) {z : ℂ} (hz : Inside z) :
    normalize target (shiftChart x) z = UniformEmbedding.diskMap x.val z :=
  ((translation target (mem_ball_zero_iff.mp x.property)).choose_spec z hz).symm

theorem shiftChart_cont : Continuous shiftChart := by
  have hc (z : ℂ) (hz : ‖z‖ = 1) : Continuous (fun x : D => UniformEmbedding.diskMap x.val z) := by
    unfold UniformEmbedding.diskMap
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro x he
    have h : conj x.val * z = -1 := by linear_combination he
    have h' := congr_arg norm h
    rw [norm_mul, Complex.norm_conj, hz, mul_one, norm_neg, norm_one] at h'
    exact (mem_ball_zero_iff.mp x.property).ne h'
  apply continuous_induced_rng.mpr
  have he (x : D) : (shiftChart x).val =
      (UniformEmbedding.diskMap x.val (pole target), UniformEmbedding.diskMap x.val (MobiusChart.second target),
        UniformEmbedding.diskMap x.val (MobiusChart.third target)) := by
    obtain ⟨h₁,h₂,h₃⟩ := normalize_marks target (shiftChart x)
    rw [← shiftChart_apply x (z := pole target) target.property.1.le,← shiftChart_apply x (z := MobiusChart.second target) target.property.2.1.le,
      ← shiftChart_apply x (z := MobiusChart.third target) target.property.2.2.1.le,h₁,h₂,h₃]
    rfl
  simp only [Function.comp_def,he]
  exact (hc _ target.property.1).prodMk
    ((hc _ target.property.2.1).prodMk (hc _ target.property.2.2.1))

theorem center_proper {s : Set ℂ} (hs : IsCompact s) (hd : s ⊆ D) :
    IsCompact (centerPoint ⁻¹' s) := by
  let S := (Subtype.val : D → ℂ) ⁻¹' s
  have hS : IsCompact S := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe]
    simpa [inter_eq_self_of_subset_right hd,inter_eq_self_of_subset_left hd] using hs
  let K := {g : Triple | spacing (marks target) ≤ spacing (marks g)}
  have hK : IsCompact K := compact_separated target ((spacing_pos _).mpr (marks_distinct _))
  have hc : Continuous (fun p : Triple × Triple => act target p.1 p.2) :=
    continuous_act continuous_const continuous_fst continuous_snd
  apply (((hS.image shiftChart_cont).prod hK).image hc).of_isClosed_subset
    (hs.isClosed.preimage center_cont)
  intro g hg
  let x : D := ⟨centerPoint g,hd hg⟩
  let k := shiftChart x
  have he : normalize target k 0 = centerPoint g := by
    rw [shiftChart_apply x (by simp [Inside])]
    simp [UniformEmbedding.diskMap,x]
  refine ⟨(k,act k target g),⟨⟨x,hg,rfl⟩,?_⟩,act_inv k target g⟩
  have h : normalize k target (normalize target g 0) = 0 := by
    change normalize k target (centerPoint g) = 0
    rw [← he,normalize_inverse target k (by simp)]
  rw [compose k target target g (by simp [Inside])] at h
  exact le_of_eq ((congrArg (fun t => spacing (marks t))
    (act_source target (act k target g))).symm.trans
      (spacing_fix _ _ h target)).symm

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitFactor -/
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
local instance bCountPalmOrbitFactor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitFactor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitFactor : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitFactor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def patch := ball (0 : ℂ) (radiusAt 1)

theorem patch_pos : 0 < hypArea patch := by
  have hi : patch ⊆ D := ball_subset_ball (r_lt 1).le
  rw [hypArea,withDensity_apply _ (show MeasurableSet patch from measurableSet_ball),
    Measure.restrict_restrict_of_subset hi]
  have h := Metric.measure_ball_pos (volume : Measure ℂ) 0 (r_pos one_pos)
  refine h.trans_le ?_
  calc
    _ = ∫⁻ _ in patch, (1 : ℝ≥0∞) := by rw [setLIntegral_const,one_mul]; rfl
    _ ≤ _ := by
      apply setLIntegral_mono area_meas
      intro z hz
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr
        (mul_nonneg two_pos.le (depth_nonneg (hi hz))))

theorem patch_finite : hypArea patch ≠ ∞ := by
  have hi : patch ⊆ D := ball_subset_ball (r_lt 1).le
  rw [hypArea,withDensity_apply _ (show MeasurableSet patch from measurableSet_ball),
    Measure.restrict_restrict_of_subset hi]
  suffices (∫⁻ z in patch, areaWeight z) ≤ ∫⁻ _ in patch, ENNReal.ofReal (Real.exp 2) by
    rw [setLIntegral_const] at this
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) this
  apply setLIntegral_mono measurable_const
  intro z hz
  have ht := (depth_lt_iff (hi hz) 1).mpr (mem_ball_zero_iff.mp hz)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by norm_num at ht; linarith))

theorem patch_center : centerMass (patch.indicator 1) =
    imageHaar target (centerPoint ⁻¹' patch) := by
  unfold centerMass
  rw [← lintegral_indicator_one (center_cont.measurable
    (show MeasurableSet patch from measurableSet_ball))]
  apply lintegral_congr
  intro g
  by_cases h : centerPoint g ∈ patch
  · rw [indicator_of_mem h,indicator_of_mem (mem_preimage.mpr h)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (mt mem_preimage.mp h)]

theorem patch_center_pos : 0 < centerMass (patch.indicator 1) := by
  rw [patch_center]
  have he : centerPoint target = 0 := same target (by simp [Inside])
  have hn : centerPoint ⁻¹' patch ∈ 𝓝 target :=
    center_cont.continuousAt (isOpen_ball.mem_nhds (by rw [he]; exact mem_ball_self (r_pos one_pos)))
  letI := groupAt target
  letI := topological target
  letI := localCompact
  exact Measure.measure_pos_of_mem_nhds Measure.haar hn

theorem patch_center_finite : centerMass (patch.indicator 1) ≠ ∞ := by
  rw [patch_center]
  have hi : closedBall (0 : ℂ) (radiusAt 1) ⊆ D := closedBall_subset_ball (r_lt 1)
  exact ne_top_of_le_ne_top (center_proper (isCompact_closedBall _ _) hi).measure_lt_top.ne
    (measure_mono (preimage_mono ball_subset_closedBall))

theorem center_finite_iff {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    centerMass f ≠ ∞ ↔ (∫⁻ z, f z ∂hypArea) ≠ ∞ := by
  have hs : MeasurableSet patch := measurableSet_ball
  have h := orbit_balance hf (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  constructor
  · intro hc he
    rw [he,ENNReal.top_mul patch_center_pos.ne'] at h
    exact ENNReal.mul_ne_top patch_finite hc h
  · intro ha he
    rw [he,ENNReal.mul_top patch_pos.ne'] at h
    exact ENNReal.mul_ne_top ha patch_center_finite h.symm

end MarkLimit

end DiskDet.TripleAction.Palm

end
end
