import DiskDet.PalmSupport
import Mathlib.MeasureTheory.Function.Floor
import DiskDet.RootPotential
import DiskDet.PerimeterDimension
import DiskDet.PerimeterMarking
import DiskDet.CarrierMeasurability

/-! ## PalmMultiplier -/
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
local instance bCountPalmMultiplier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmMultiplier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmMultiplier : Nonempty B := ⟨unitMark⟩
local instance probPalmMultiplier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! A continuous multiplier on two realizable traces, including both zero modes. -/
open ModeChange
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem multiply_length {k : ℕ → ℕ} (hk : StrictMono k) {v w : Ω}
    (hv : represents ha hb k v) (hw : represents ha hb k w)
    (d : C(ℂ, ℝ)) (he : ∀ i, w i = v i + d (rays i)) :
    lengthOf ha hb w = (lengthOf ha hb v).withDensity (fun z => stretch a (d z.val)) := by
  obtain ⟨x,hx,hvx,hμ⟩ := hv
  obtain ⟨y,hy,hwy,hν⟩ := hw
  let b : C(ℂ, ℝ) := ⟨fun z => d z + v 0 - w 0, by fun_prop⟩
  have hb' (i : ℕ) : observe y i = observe x i + b (rays i) := by
    rw [hwy,hvx,recenter,recenter,he i]
    change _ = _ + (d (rays i) + v 0 - w 0)
    ring
  have h := smooth_limit a hx hy b hb' hk hμ hν
  unfold lengthOf
  rw [h,withDensity_smul_measure,← withDensity_smul' _ _ (show stretch a (w 0) ≠ ∞ from
    ENNReal.ofReal_ne_top),← withDensity_smul' _ _ (show stretch a (v 0) ≠ ∞ from
    ENNReal.ofReal_ne_top)]
  congr 1
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_coe_nnreal,smooth_at,ray,
    Complex.ofReal_one,one_mul,stretch]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  change ENNReal.ofReal (Real.exp (_ + a/2 * (d z.val + v 0 - w 0))) = _
  congr 2
  ring

theorem correction_extension (a : ℝ) (g : Triple) :
    ∃ d : C(ℂ, ℝ), EqOn d (correction a g) (closedBall 0 1) := by
  have hd : ContinuousOn (deriv (MobiusChart.normalize g target)) (closedBall (0 : ℂ) 1) :=
    fun _ hz => (analytic_closed g target hz).deriv.continuousAt.continuousWithinAt
  have hl : ContinuousOn (logTerm g target) (closedBall (0 : ℂ) 1) :=
    hd.norm.log (fun _ hz => norm_ne_zero_iff.mpr (deriv_closed_ne_zero g target hz))
  have hc : ContinuousOn (correction a g) (closedBall (0 : ℂ) 1) :=
    continuousOn_const.sub (continuousOn_const.mul hl)
  let f : C(closedBall (0 : ℂ) 1,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨F,hF⟩ := f.exists_restrict_eq isClosed_closedBall
  exact ⟨F,fun z hz => DFunLike.congr_fun hF ⟨z,hz⟩⟩

theorem smooth_correction (g : Triple) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      lengthOf ha hb (pulled g target (charge a) rays (x,c + offset a g target)) =
        (lengthOf ha hb (pulled g target (boundaryCharge a) rays (x,c))).withDensity
          (regularWeight a g) := by
  obtain ⟨k,hk,D,hd,hfull,hr⟩ := support_set ha hb
  obtain ⟨d,he⟩ := correction_extension a g
  filter_upwards [recentered_chart g target (charge a) hd hfull,
    recentered_chart g target (boundaryCharge a) hd hfull] with x hq hQ c
  have he' : regularWeight a g = fun z : B => stretch a (d z.val) := by
    funext z
    rw [regularWeight,he (show z.val ∈ closedBall (0:ℂ) 1 by
      simp [mem_closedBall,z.property])]
  rw [he']
  apply multiply_length ha hb hk (hr _ (hQ c)) (hr _ (hq _)) d
  intro i
  rw [probe_correction,he (show rays i ∈ closedBall (0:ℂ) 1 by
    simpa [mem_closedBall] using (rays_lt i).le)]

end DiskDet.TripleAction.Palm

end
end

/-! ## ThickCover -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdThickCover : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountThickCover : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactThickCover : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Exponential nets at the integer radial scales and the covariance
loss when replacing a boundary root by the nearest left grid point. -/
open Real
def gridSize (n : ℕ) := ⌈2*π*exp (n:ℝ)⌉₊ + 1
def gridIndex (n : ℕ) (z : B) := ⌊(z.val.arg + π) * exp (n:ℝ)⌋₊
def gridPt (n k : ℕ) := point ((k:ℝ) / exp (n:ℝ) - π)

theorem grid_meas (n : ℕ) : Measurable (gridIndex n) :=
  (((Complex.measurable_arg.comp measurable_subtype_coe).add_const π).mul_const _).nat_floor

theorem grid_lt (n : ℕ) (z : B) : gridIndex n z < gridSize n := by
  have h : 0 ≤ z.val.arg + π := by linarith [Complex.neg_pi_lt_arg z.val]
  apply Nat.lt_succ_of_le
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (mul_nonneg h (exp_pos (n:ℝ)).le)).trans (le_trans ?_ (Nat.le_ceil _))
  exact mul_le_mul_of_nonneg_right (by linarith [Complex.arg_le_pi z.val]) (exp_pos _).le

theorem grid_count (n : ℕ) : (gridSize n:ℝ) ≤ (2*π+2)*exp (n:ℝ) := by
  unfold gridSize
  push_cast
  nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 2*π*exp (n:ℝ) by positivity),
    Real.one_le_exp_iff.mpr (Nat.cast_nonneg (α := ℝ) n)]

theorem grid_near (n : ℕ) (z : B) :
    ‖(gridPt n (gridIndex n z)).val - z.val‖ ≤ 2 * exp (-(n:ℝ)) := by
  let x := (gridIndex n z:ℝ) / exp (n:ℝ) - π
  have hangle : |x-z.val.arg| ≤ exp (-(n:ℝ)) := by
    have h : 0 ≤ z.val.arg + π := by linarith [Complex.neg_pi_lt_arg z.val]
    have h₁ : (gridIndex n z:ℝ) ≤ (z.val.arg + π) * exp (n:ℝ) :=
      Nat.floor_le (mul_nonneg h (exp_pos _).le)
    have h₂ : (z.val.arg + π) * exp (n:ℝ) < (gridIndex n z:ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hu := (div_le_iff₀ (exp_pos _)).mpr h₁
    have hl : z.val.arg + π < ((gridIndex n z:ℝ)+1) / exp (n:ℝ) :=
      (lt_div_iff₀ (exp_pos _)).mpr h₂
    rw [add_div,one_div,← Real.exp_neg] at hl
    unfold x
    rw [abs_le]
    constructor <;> linarith [exp_pos (-(n:ℝ))]
  have ez : (point z.val.arg).val = z.val := by
    simpa [point, z.property] using Complex.norm_mul_exp_arg_mul_I z.val
  have e : ((point (x - z.val.arg)).val - 1) * z.val = (point x).val - z.val := by
    rw [sub_mul, one_mul]
    congr 1
    calc
      _ = (point (x - z.val.arg)).val * (point z.val.arg).val := by rw [ez]
      _ = _ := by simp [point, ← Complex.exp_add, ← add_mul]
  have h := congrArg norm e
  rw [norm_mul, z.property, mul_one] at h
  change ‖(point x).val - z.val‖ ≤ _
  rw [← h]
  have hn : ‖((x - z.val.arg : ℝ) : ℂ) * Complex.I‖ ≤ exp (-(n:ℝ)) := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hangle
  exact (Complex.norm_exp_sub_one_le (hn.trans (exp_le_one_iff.mpr (by simp)))).trans
    (mul_le_mul_of_nonneg_left hn (by norm_num))

theorem grid_lower (n : ℕ) (z : B) :
    2*(n:ℝ) - 4 ≤ K (pt n (gridPt n (gridIndex n z))) (ray 1 z) := by
  let w := gridPt n (gridIndex n z)
  rw [K,pt,ray,chord,mul_one]
  have hi : 1-radiusAt n ≤ exp (-(n:ℝ)) := by
    rw [← r_time]
    nlinarith [r_nonneg n,r_lt n]
  have ht : ‖z.val - (radiusAt n : ℂ) * w.val‖ ≤ 3 * exp (-(n:ℝ)) := by
    have hh := norm_sub_le_norm_sub_add_norm_sub z.val w.val ((radiusAt n : ℂ)*w.val)
    rw [norm_sub_rev z.val w.val,← one_sub_mul,← Complex.ofReal_one, ← Complex.ofReal_sub,norm_mul,
      w.property,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (r_lt n))] at hh
    exact hh.trans (by have hw := grid_near n z; change ‖w.val-z.val‖ ≤ _ at hw; linarith)
  have hp := norm_sub_norm_le z.val ((radiusAt n : ℂ)*w.val)
  rw [z.property,radial_norm (r_nonneg n)] at hp
  have hl := Real.log_le_log ((sub_pos.mpr (r_lt n)).trans_le hp) ht
  rw [Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at hl
  change _ ≤ -2 * Real.log ‖z.val - (radiusAt n : ℂ)*w.val‖
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end DiskDet.TripleAction

end
end

/-! ## RecoveryThickCarrier -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdThickCarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountThickCarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactThickCarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Cover typical roots by cells selected by the height at their deterministic centers. -/
def netProbes : Probes where
  z i _ := pt i.unpair.1 (gridPt i.unpair.1 i.unpair.2)
  cont _ := continuous_const
  inside _ _ := pt_lt _ _

def readNet (p : B × Ω) (j : ℕ) := p.2 (Nat.pair j (gridIndex j p.1))

theorem readNet_meas (j : ℕ) : Measurable (fun p => readNet p j) := by
  have h : Measurable (fun p : Ω × ℕ => p.1 (Nat.pair j p.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (X := fun _ : ℕ => ℝ) (Nat.pair j k)
  exact h.comp (measurable_snd.prodMk ((grid_meas j).comp measurable_fst))

def high (c : ℝ) (x : Ω) (j : ℕ) (i : Fin (gridSize j)) : Set B :=
  if 2*c*j < pathAt (gridPt j i) x j then closedBall (gridPt j i) (2*Real.exp (-(j:ℝ))) else ∅

theorem high_meas (c : ℝ) (x : Ω) (j : ℕ) (i : Fin (gridSize j)) : MeasurableSet (high c x j i) := by
  unfold high
  split
  · exact isClosed_closedBall.measurableSet
  · exact MeasurableSet.empty

theorem net_carrier {a c : ℝ} (ha : 0 < a) (hb : a < 2) (hc : 2*c < a) :
    ∀ᵐ x ∂Pstd, ∀ᵐ z ∂(sub_limit ha hb x : Measure B),
      ∀ᶠ j : ℕ in atTop, z ∈ ⋃ i, high c x j i := by
  let b := (a-2*c)/4
  have hb' : 0 < b := by unfold b; linarith
  let P := fun p => ∀ᶠ j : ℕ in atTop, -readNet p j ≤ 2*b*j
  have hm : MeasurableSet {p | P p} := by
    simp only [P,eventually_atTop,setOf_exists,setOf_forall]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => measurableSet_le (readNet_meas k).neg measurable_const
  have hs (z : B) : ∀ᵐ x ∂Pstd, P (netProbes.seen (x,z)) := by
    simpa only [P,readNet,Probes.seen,netProbes,Nat.unpair_pair,sub_zero,pathAt] using
      moving_neg (fun j => gridPt j (gridIndex j z)) hb' 0
  filter_upwards [netProbes.rooted_ae ha hb hm hs] with x hx
  filter_upwards [hx] with z hz
  filter_upwards [hz,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*a/(2*b)))]
    with j hj hlarge
  let i : Fin (gridSize j) := ⟨gridIndex j z,grid_lt j z⟩
  refine mem_iUnion.mpr ⟨i,?_⟩
  have hh : 2*c*j < pathAt (gridPt j i) x j := by
    simp only [readNet,Probes.cleared,netProbes,Nat.unpair_pair] at hj
    have hbig := (div_lt_iff₀ (by positivity : 0 < 2*b)).mp hlarge
    have hK := mul_le_mul_of_nonneg_left (grid_lower j z) ha.le
    unfold b at hj hbig
    unfold pathAt
    change 2*c*j < obs (pt j (gridPt j (gridIndex j z))) x
    nlinarith
  rw [high,if_pos hh,mem_closedBall,dist_comm,Subtype.dist_eq,dist_eq_norm]
  exact grid_near j z

end DiskDet.TripleAction

end
end

/-! ## ThickCost -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdThickCost : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountThickCost : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactThickCost : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Hausdorff cover cost under the original Gaussian coordinates. -/
open Real
def meshCost (n : ℕ) := ENNReal.ofReal (4*exp (-(n:ℝ)))

def cellCost (c d : ℝ) (j : ℕ) (i : Fin (gridSize j)) (x : Ω) : ℝ≥0∞ :=
  if 2*c*j < pathAt (gridPt j i) x j then meshCost j ^ d else 0

def netCost (c d : ℝ) (j : ℕ) (x : Ω) := ∑ i, cellCost c d j i x

theorem cell_meas (c d : ℝ) (j : ℕ) (i : Fin (gridSize j)) :
    Measurable (cellCost c d j i) :=
  Measurable.ite (measurableSet_lt measurable_const (obs_meas _)) measurable_const measurable_const

theorem net_meas (c d : ℝ) (j : ℕ) : Measurable (netCost c d j) :=
  Finset.measurable_fun_sum _ fun i _ => cell_meas _ _ _ i

theorem mesh_zero : Tendsto meshCost atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa only [mul_zero, ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal (ht.const_mul 4))

theorem high_diam (c : ℝ) (x : Ω) (j : ℕ) (i : Fin (gridSize j)) :
    EMetric.diam (high c x j i) ≤ meshCost j := by
  apply Metric.ediam_le_of_forall_dist_le
  intro u hu v hv
  unfold high at hu hv
  split at hu
  next h =>
    rw [if_pos h] at hv
    rw [mem_closedBall] at hu hv
    linarith [dist_triangle u (gridPt j i) v,dist_comm (gridPt j i) v]
  next => exact False.elim hu

theorem net_cost_le (c : ℝ) {d : ℝ} (hd : 0 < d) (x : Ω) (j : ℕ) :
    (∑ i, EMetric.diam (high c x j i) ^ d) ≤ netCost c d j x := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 2*c*j < pathAt (gridPt j i) x j
  · rw [cellCost,if_pos h]
    exact ENNReal.rpow_le_rpow (high_diam c x j i) hd.le
  · simp only [cellCost,high,if_neg h,EMetric.diam_empty,ENNReal.zero_rpow_of_pos hd,le_refl]

theorem cell_mean {c : ℝ} (hc : 0 < c) (d : ℝ) (j : ℕ) (i : Fin (gridSize j)) :
    (∫⁻ x, cellCost c d j i x ∂Pstd) ≤ meshCost j ^ d * ENNReal.ofReal (exp (-c^2*j)) := by
  let E := {x | 2*c*j < pathAt (gridPt j i) x j}
  have hm : MeasurableSet E := measurableSet_lt measurable_const (obs_meas _)
  have he : cellCost c d j i = E.indicator (fun _ => meshCost j ^ d) := by
    funext x
    simp only [cellCost,indicator,E,mem_setOf_eq]
  rw [he,lintegral_indicator hm, setLIntegral_const]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
  simpa [E] using path_bound (gridPt j i) j hc 0

theorem net_mean {c : ℝ} (hc : 0 < c) (d : ℝ) (j : ℕ) :
    (∫⁻ x, netCost c d j x ∂Pstd) ≤
      ENNReal.ofReal (((2*π+2) * 4 ^ d) * exp ((1-d-c^2)*j)) := by
  unfold netCost
  rw [lintegral_finset_sum _ fun i _ => cell_meas _ _ _ i]
  refine (Finset.sum_le_sum (fun i _ => cell_mean hc d j i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,meshCost,
    ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (grid_count j) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.exp_mul]
  apply le_of_eq
  rw [show (1-d-c^2)*(j:ℝ) = j + (-(j:ℝ)*d) + -c^2*j by ring,exp_add,exp_add]
  ring

theorem net_cost_vanish {c d : ℝ} (hc : 0 < c) (hd : 1-c^2 < d) :
    ∀ᵐ x ∂Pstd, liminf (fun j => netCost c d j x) atTop = 0 := by
  have ht : Tendsto (fun j : ℕ => exp ((1-d-c^2)*j)) atTop (𝓝 0) := by
    simp_rw [mul_comm (1-d-c^2),Real.exp_nat_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
  have hl := ENNReal.tendsto_ofReal (ht.const_mul ((2*π+2)*4^d))
  rw [mul_zero,ENNReal.ofReal_zero] at hl
  have he := (lintegral_liminf_le (μ := Pstd) (net_meas c d)).trans
    (liminf_le_liminf (Eventually.of_forall (net_mean hc d)))
  rw [hl.liminf_eq] at he
  exact (lintegral_eq_zero_iff (Measurable.liminf (net_meas c d))).mp (nonpos_iff_eq_zero.mp he)

end DiskDet.TripleAction

end
end

/-! ## SubcriticalUpper -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdUpperDim : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountUpperDim : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactUpperDim : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Upper Hausdorff dimension of a full-mass Borel carrier for circle chaos. -/
open PerimeterDimension

theorem carrier_bound {a c d : ℝ} (ha : 0 < a) (hb : a < 2)
    (hc : 0 < c) (hc' : 2*c < a) (hd : 1-c^2 < d) :
    ∀ᵐ x ∂Pstd, fullMassDimension (sub_limit ha hb x : Measure B) ≤ ENNReal.ofReal d := by
  have hd' : 0 < d := by nlinarith
  filter_upwards [net_cost_vanish hc hd,net_carrier ha hb hc'] with x hx hy
  let S (k : ℕ) := ⋂ j ≥ k, ⋃ i, high c x j i
  have hS (k) : MeasurableSet (S k) := MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion (high_meas c x j)
  have hn (k) : μH[d] (S k) = 0 := by
    apply le_antisymm _ bot_le
    have H := Measure.hausdorffMeasure_le_liminf_sum d (S k) meshCost mesh_zero (high c x)
      (Eventually.of_forall (high_diam c x))
      ((eventually_ge_atTop k).mono fun j hj => iInter₂_subset j hj)
    exact H.trans ((liminf_le_liminf (Eventually.of_forall (net_cost_le c hd' x))).trans_eq hx)
  have hf : (sub_limit ha hb x : Measure B) (⋃ k, S k)ᶜ = 0 := by
    filter_upwards [hy] with z hz
    obtain ⟨k,hk⟩ := eventually_atTop.mp hz
    exact mem_iUnion.mpr ⟨k,mem_iInter₂.mpr hk⟩
  have h0 : μH[d] (⋃ k, S k) = 0 := measure_iUnion_null hn
  have hE : fullMassDimension (sub_limit ha hb x : Measure B) ≤ dimH (⋃ k, S k) :=
    iInf_le_of_le (⋃ k, S k) (iInf_le_of_le (MeasurableSet.iUnion hS) (iInf_le _ hf))
  refine hE.trans ?_
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hd'.le]
  exact dimH_le_of_hausdorffMeasure_ne_top (d := ⟨d,hd'.le⟩) (h0.trans_ne ENNReal.zero_ne_top)

theorem sub_dimension_upper {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, fullMassDimension (sub_limit ha hb x : Measure B) ≤
      ENNReal.ofReal (1-a^2/4) := by
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  let c := fun n => a/2 * (1-ε n/2)
  let d := fun n => 1-(c n)^2 + ε n
  have he (n) : 0 < ε n := by unfold ε; positivity
  have he' (n) : ε n ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have hc (n) : 0 < c n := mul_pos (half_pos ha) (by linarith [he' n])
  have hc' (n) : 2*c n < a := by unfold c; nlinarith [mul_pos ha (he n)]
  have hd (n) : 1-(c n)^2 < d n := lt_add_of_pos_right _ (he n)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto c atTop (𝓝 (a/2)) := by
    simpa only [zero_div,sub_zero,mul_one] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.div_const 2)).const_mul (a/2)
  have hl : Tendsto d atTop (𝓝 (1-a^2/4)) := by
    simpa only [add_zero,div_pow,show (2:ℝ)^2 = 4 by norm_num] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (ht'.pow 2)).add ht
  filter_upwards [ae_all_iff.mpr (fun n => carrier_bound ha hb (hc n) (hc' n) (hd n))] with x hx
  exact ge_of_tendsto (ENNReal.tendsto_ofReal hl) (Eventually.of_forall hx)

end DiskDet.TripleAction

end
end

/-! ## EnergyCarrier -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdEnergyCarrier : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountEnergyCarrier : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactEnergyCarrier : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Convert almost-everywhere finiteness of the boundary potential
to the lower Hausdorff dimension bound for every Borel carrier. -/
open PerimeterDimension

theorem reciprocal_dist {w z : B} (hz : z ≠ w) (b : ℝ) :
    edist z w ^ (b^2/2) * ENNReal.ofReal (kernel b 1 (w,z)) = 1 := by
  have h : 0 < ‖z.val-w.val‖ := norm_sub_pos_iff.mpr (mt Subtype.ext hz)
  rw [edist_dist,Subtype.dist_eq,dist_eq_norm,ENNReal.ofReal_rpow_of_pos h,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _),Real.rpow_def_of_pos h,kernel,
    Complex.ofReal_one,one_mul,← Real.exp_add,neg_mul,mul_comm (Real.log _),
    add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one]

theorem potential_diam (μ : Measure B) [NoAtoms μ] (b : ℝ) {s : Set B} {w : B}
    (hw : w ∈ s) :
    μ s ≤ EMetric.diam s ^ (b^2/2) * rieszValue b w μ := by
  let t := {z | edist z w ≤ EMetric.diam s}
  have ht : MeasurableSet t := measurableSet_le (by fun_prop) measurable_const
  have hs : s ⊆ t := fun _ hz => EMetric.edist_le_diam_of_mem hz hw
  refine (measure_mono hs).trans ?_
  unfold rieszValue
  have hm : Measurable (fun z => ENNReal.ofReal (kernel b 1 (w,z))) :=
    ((measurable_kernel b 1).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [← lintegral_const_mul _ hm,← lintegral_indicator_one ht]
  apply lintegral_mono_ae
  have hne : ∀ᵐ z ∂μ, z ≠ w := by simp [ae_iff]
  filter_upwards [hne] with z hz
  by_cases h : z ∈ t
  · rw [indicator_of_mem h,Pi.one_apply,← reciprocal_dist hz b]
    exact mul_le_mul_right' (ENNReal.rpow_le_rpow h (by positivity)) _
  · rw [indicator_of_notMem h]
    exact zero_le _

theorem restrict_potential_le (μ : Measure B) [NoAtoms μ] (b : ℝ) {U : Set B}
    (hu : MeasurableSet U) {C : ℝ≥0∞} (hc : C ≠ 0) (hf : C ≠ ∞)
    (h : ∀ w ∈ U, rieszValue b w μ ≤ C) :
    C⁻¹ • μ.restrict U ≤ μH[b^2/2] := by
  apply Measure.le_hausdorffMeasure _ _ 1 zero_lt_one
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hu]
  rcases (s ∩ U).eq_empty_or_nonempty with he|⟨w,hw,hw'⟩
  · simp [he]
  refine le_trans (mul_le_mul_left' (measure_mono (inter_subset_left (s := s) (t := U))) _) ?_
  refine le_trans (mul_le_mul_left' (potential_diam μ b hw) _) ?_
  rw [← mul_assoc,mul_comm C⁻¹,mul_assoc]
  exact (mul_le_mul_left' (mul_le_mul_left' (h w hw') _) _).trans
    (by rw [ENNReal.inv_mul_cancel hc hf,mul_one])

theorem energy_carrier (M : FiniteMeasure B) [NoAtoms (M : Measure B)]
    (hpos : (M : Measure B) univ ≠ 0) (b : ℝ)
    (h : ∀ᵐ z ∂(M : Measure B), rieszValue b z M ≠ ∞) :
    ENNReal.ofReal (b^2/2) ≤ fullMassDimension (M : Measure B) := by
  let μ : Measure B := M
  let U := fun n : ℕ => {z | rieszValue b z μ ≤ (n:ℝ≥0∞)+1}
  have hu (n) : MeasurableSet (U n) :=
    measurableSet_le (potential_meas b (M := fun _ => M) measurable_const measurable_id) measurable_const
  refine le_iInf fun E => le_iInf fun hE => le_iInf fun he => ?_
  let d : ℝ≥0 := ⟨b^2/2,by positivity⟩
  have hd : ENNReal.ofReal (b^2/2) = d := by
    rw [ENNReal.ofReal,Real.toNNReal_of_nonneg d.property]
  rw [hd]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  have hz' (n : ℕ) : μ (E ∩ U n) = 0 := by
    have hl := restrict_potential_le μ b (hu n) (C := (n:ℝ≥0∞)+1)
      (by positivity) (by finiteness) (fun _ hw => hw) E
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' (hu n)] at hl
    have hh := nonpos_iff_eq_zero.mp (hl.trans_eq hz)
    exact (mul_eq_zero.mp hh).resolve_left (ENNReal.inv_ne_zero.mpr (by finiteness))
  have he' : ∀ᵐ z ∂μ, z ∈ E := he
  apply hpos
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h,he',measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hz')] with z hz₀ hz₁ hz₂ _
  obtain ⟨n,hn⟩ := exists_nat_gt (rieszValue b z μ).toReal
  have hi : rieszValue b z μ ≤ (n:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hz₀]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq (ENNReal.ofReal_natCast _)
  exact hz₂ (mem_iUnion.mpr ⟨n,hz₁,hi.trans le_self_add⟩)

end DiskDet.TripleAction

end
end

/-! ## SubcriticalDimension -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubDim : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubDim : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactSubDim : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! The full-mass Hausdorff dimension in the radial construction.
This includes normalization and the three-mark bias, without assuming
a boundary length theorem for the semicircle field. -/
open PerimeterDimension
local instance nonemptyDim : Nonempty B := ⟨unitMark⟩
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sub_dimension_lower :
    ∀ᵐ x ∂Pstd, ENNReal.ofReal (1-a^2/4) ≤
      fullMassDimension (sub_limit ha hb x : Measure B) := by
  let D := 1-a^2/4
  have hD : 0 < D := by unfold D; nlinarith
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  let b := fun n => Real.sqrt (2*(D-D*ε n))
  have he (n) : 0 < ε n := by unfold ε; positivity
  have he' (n) : ε n ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
  have hs (n) : b n ^ 2 / 2 = D-D*ε n := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith [he' n])]
    ring
  have hlt (n) : b n ^ 2 / 2 < D := by rw [hs]; exact sub_lt_self _ (mul_pos hD (he n))
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => b n ^ 2 / 2) atTop (𝓝 D) := by
    simpa only [hs,mul_zero,sub_zero] using
      (tendsto_const_nhds (x := D)).sub (ht.const_mul D)
  filter_upwards [sub_atomless ha hb,sub_positive_open ha hb isOpen_univ univ_nonempty,
    ae_all_iff.mpr (fun n => rooted_potential ha hb (hlt n))] with x hx hp h
  exact le_of_tendsto (ENNReal.tendsto_ofReal hl)
    (Eventually.of_forall fun n => energy_carrier _ hp.ne' (b n) (h n))

theorem sub_dimension :
    ∀ᵐ x ∂Pstd, fullMassDimension (sub_limit ha hb x : Measure B) =
      ENNReal.ofReal (1-a^2/4) := by
  filter_upwards [sub_dimension_lower ha hb,sub_dimension_upper ha hb] with x hl hu
  exact le_antisymm hu hl

theorem dim_unit (μ : Measure B) (h : μ univ ≠ ∞) :
    fullMassDimension (DiskDet.Boundary.unitPerimeter μ) = fullMassDimension μ := by
  apply dimension_of_equivalent
  · intro s hs
    rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul,hs,mul_zero]
  · intro s hs
    rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (ENNReal.inv_ne_zero.mpr h)

theorem sub_circle_dimension :
    ∀ᵐ x ∂Pstd, fullMassDimension (sub_limit ha hb x).normalize.toMeasure =
      ENNReal.ofReal (1-a^2/4) := by
  filter_upwards [sub_dimension ha hb,sub_positive_open ha hb isOpen_univ univ_nonempty] with x hd hp
  have hn : sub_limit ha hb x ≠ 0 := fun h => hp.ne' (by rw [h];rfl)
  rw [PerimeterDraw.normalized_eval _ hn]
  exact (dim_unit _ (measure_ne_top _ _)).trans hd

theorem sub_marked_dimension :
    ∀ᵐ x ∂sub_tilt ha hb,
      fullMassDimension (DiskDet.Boundary.unitPerimeter (sub_inserted ha hb x)) =
      ENNReal.ofReal (1-a^2/4) := by
  rw [sub_tilt_equivalent ha hb]
  filter_upwards [sub_finite_positive ha hb,sub_dimension ha hb] with x hp hd
  rw [dim_unit _ hp.2.1.ne,sub_inserted,
    dimension_withDensity _ (measurable_insertion a).ennreal_ofReal
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')]
  exact hd

end DiskDet.TripleAction

end
end

/-! ## SubcriticalSeparation -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRadialSeparation : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRadialSeparation : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRadialSeparation : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Actual pushforward laws of the biased radial unit perimeter. -/
open PerimeterDimension
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

open Classical in
def sub_unit (x : Ω) : ProbabilityMeasure B :=
  if h : sub_inserted ha hb x univ ≠ 0 ∧ sub_inserted ha hb x univ ≠ ∞ then
    ⟨DiskDet.Boundary.unitPerimeter (sub_inserted ha hb x), by
      constructor
      rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul,
        ENNReal.inv_mul_cancel h.1 h.2]⟩
  else diracProba unitMark

theorem sub_unit_meas : Measurable (sub_unit ha hb) := by
  classical
  have hm (s : Set B) (hs : MeasurableSet s) :
      Measurable (fun x => sub_inserted ha hb x s) :=
    (Measure.measurable_coe hs).comp (sub_inserted_measurable ha hb)
  have hu := hm _ MeasurableSet.univ
  have he : MeasurableSet {x | sub_inserted ha hb x univ ≠ 0 ∧ sub_inserted ha hb x univ ≠ ∞} :=
    (hu (measurableSet_singleton 0)).compl.inter (hu (measurableSet_singleton ∞)).compl
  suffices Measurable (fun x => (sub_unit ha hb x).toMeasure) from this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have H (x : Ω) : (sub_unit ha hb x).toMeasure s =
      if sub_inserted ha hb x univ ≠ 0 ∧ sub_inserted ha hb x univ ≠ ∞
      then (sub_inserted ha hb x univ)⁻¹ * sub_inserted ha hb x s
      else (diracProba unitMark).toMeasure s := by
    unfold sub_unit
    split
    · exact Measure.smul_apply _ _ _
    · rfl
  simp_rw [H]
  exact Measurable.ite he (hu.inv.mul (hm s hs)) measurable_const

theorem sub_unit_eq :
    ∀ᵐ x ∂sub_tilt ha hb, (sub_unit ha hb x).toMeasure =
      DiskDet.Boundary.unitPerimeter (sub_inserted ha hb x) := by
  rw [sub_tilt_equivalent ha hb]
  filter_upwards [sub_finite_positive ha hb] with x hx
  rw [sub_unit,dif_pos ⟨hx.1.ne',hx.2.1.ne⟩]
  rfl

theorem sub_unit_diffuse :
    ∀ᵐ x ∂sub_tilt ha hb, NoAtoms (sub_unit ha hb x).toMeasure := by
  have h := sub_finite_positive ha hb
  rw [← sub_tilt_equivalent ha hb] at h
  filter_upwards [h,sub_unit_eq ha hb] with x hx he
  rw [he]
  haveI := hx.2.2.1
  unfold DiskDet.Boundary.unitPerimeter
  constructor
  intro w
  rw [Measure.smul_apply,measure_singleton,smul_zero]

def sub_boundary_law : ProbabilityMeasure (ProbabilityMeasure B) :=
  ⟨(sub_tilt ha hb).map (sub_unit ha hb), by
    haveI := sub_tilt_probability ha hb
    exact Measure.isProbabilityMeasure_map (sub_unit_meas ha hb).aemeasurable⟩

theorem sub_boundary_dimension :
    ∀ᵐ ν ∂(sub_boundary_law ha hb).toMeasure, fullMassDimension ν.toMeasure =
      ENNReal.ofReal (1-a^2/4) := by
  apply (ae_map_iff (sub_unit_meas ha hb).aemeasurable
    (measurable_fullMassDimension (measurableSet_singleton (ENNReal.ofReal (1-a^2/4))))).mpr
  filter_upwards [sub_unit_eq ha hb,sub_marked_dimension ha hb] with x he hd
  exact (congrArg fullMassDimension he).trans hd

theorem sub_boundary_separation {b : ℝ} (hc : 0 < b) (hd : b < 2) (hne : a ≠ b) :
    (sub_boundary_law ha hb).toMeasure.MutuallySingular (sub_boundary_law hc hd).toMeasure := by
  refine singular_of_fullMassDimension ?_ (sub_boundary_dimension ha hb) (sub_boundary_dimension hc hd)
  intro h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 1-a^2/4),
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 1-b^2/4)] at he
  rcases lt_or_gt_of_ne hne with h|h <;> nlinarith

def sub_sampled := PerimeterSampling.markedLaw
  (⟨sub_tilt ha hb,sub_tilt_probability ha hb⟩ : ProbabilityMeasure Ω)
    (sub_unit ha hb) (sub_unit_meas ha hb)

theorem sub_sampled_distinct :
    ∀ᵐ z ∂(sub_sampled ha hb).toMeasure,
      z.2.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2 ∧ z.2.2.1 ≠ z.2.2.2 :=
  PerimeterSampling.three_marks_distinct _ _ _ (sub_unit_diffuse ha hb)

end DiskDet.TripleAction

end
end

/-! ## PalmPerimeterMap -/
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
local instance bCountPalmPerimeterMap : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmPerimeterMap : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmPerimeterMap : Nonempty B := ⟨unitMark⟩
local instance probPalmPerimeterMap : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! The marked radial length in an arbitrary chart is the transported
unit length times the prescribed perimeter. -/
open ModeChange
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem view_length (t : Triple) :
    ∀ᵐ g ∂imageHaar t, ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      lengthOf ha hb (view a g (x,c)) =
        stretch a c • (sub_inserted ha hb x).map (edge target g) := by
  filter_upwards [marked_transport ha hb t] with g hg
  filter_upwards [hg,smooth_correction ha hb g,with_correction ha hb g] with x hx he hc c
  rw [hx c,he c,hc c]

def placed (g : Triple) (x : Ω) (L : ℝ) : R :=
  (view a g (rescaled ha hb x L),
    ENNReal.ofReal L • (sub_unit ha hb x).toMeasure.map (edge target g))

theorem placed_mass (g : Triple) (x : Ω) (L : ℝ) :
    (placed ha hb g x L).2 univ = ENNReal.ofReal L := by
  rw [placed,Measure.smul_apply,Measure.map_apply (edge_meas target g) MeasurableSet.univ,
    preimage_univ,measure_univ,smul_eq_mul,mul_one]

theorem placed_eq (t : Triple) :
    ∀ᵐ g ∂imageHaar t, ∀ᵐ x ∂sub_tilt ha hb, ∀ L : ℝ, 0 < L →
      embedded ha hb g x L = placed ha hb g x L := by
  filter_upwards [view_length ha hb t] with g hg
  have hu := sub_unit_eq ha hb
  rw [sub_tilt_equivalent ha hb] at hu ⊢
  filter_upwards [hg,hu,sub_finite_positive ha hb] with x hx he hm L hL
  have hpos : 0 < markedMass ha hb x := ENNReal.toReal_pos hm.1.ne' hm.2.1.ne
  have hscale : stretch a (shift a (markedMass ha hb x) L) =
      ENNReal.ofReal L * (sub_inserted ha hb x univ)⁻¹ := by
    rw [shift,exact_scale ha (div_pos hL hpos),ENNReal.ofReal_div_of_pos hpos,
      markedMass,Measure.real,ENNReal.ofReal_toReal hm.2.1.ne,div_eq_mul_inv]
  refine Prod.ext rfl ?_
  change lengthOf ha hb (view a g (x,shift a (markedMass ha hb x) L)) =
    ENNReal.ofReal L • (sub_unit ha hb x).toMeasure.map (edge target g)
  rw [hx,hscale,he,DiskDet.Boundary.unitPerimeter,Measure.map_smul,smul_smul]

theorem placed_joint (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × R → ℝ≥0∞, Measurable F →
      (∫⁻ x, jointDraw a t (record ha hb x) F ∂Pstd) =
      c * ∫⁻ g, ∫⁻ L : ℝ in Ioi 0, marginal ha hb L *
        (∫⁻ x, F (g,placed ha hb g x L) ∂sub_tilt ha hb) ∂volume ∂imageHaar t := by
  obtain ⟨c,hc,ht,h⟩ := radial_joint ha hb t
  refine ⟨c,hc,ht,?_⟩
  intro F hf
  rw [h F hf]
  apply congrArg (c * ·)
  apply lintegral_congr_ae
  filter_upwards [placed_eq ha hb t] with g hg
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  apply congrArg (marginal ha hb L * ·)
  apply lintegral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx L hL]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmMarkProbability -/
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
local instance bCountPalmMarkProbability : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmMarkProbability : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmMarkProbability : Nonempty B := ⟨unitMark⟩
local instance probPalmMarkProbability : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! Replace the three unnormalized boundary integrations by probability sampling.
The perimeter in the test remains the original one. -/
open ModeChange PerimeterDraw CriticalLocalization

def sampleAt (t : Triple) (p : R) (F : Triple × R → ℝ≥0∞) :=
  ∫⁻ w, ∫⁻ z, ∫⁻ u, F (cyclic t (w,z,u),p)
    ∂DiskDet.Boundary.unitPerimeter p.2 ∂DiskDet.Boundary.unitPerimeter p.2
    ∂DiskDet.Boundary.unitPerimeter p.2

def sampling (a : ℝ) (t : Triple) (p : R) (F : Triple × R → ℝ≥0∞) :=
  ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-boundaryCharge a * c)) *
    sampleAt t (move a c p) F

def divideMarks (F : Triple × R → ℝ≥0∞) (p : Triple × R) := invCube p.2.2 * F p

theorem divide_meas {F : Triple × R → ℝ≥0∞} (hf : Measurable F) :
    Measurable (divideMarks F) := (invCube_meas.comp measurable_snd.snd).mul hf

theorem sampling_eq (a : ℝ) (t : Triple) (p : R) (F : Triple × R → ℝ≥0∞) :
    sampling a t p F = jointDraw a t p (divideMarks F) := by
  apply lintegral_congr
  intro c
  exact congrArg (ENNReal.ofReal (Real.exp (-boundaryCharge a * c)) * ·)
    (cube_test (move a c p).2 (fun w z u => F (cyclic t (w,z,u),move a c p)))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sample_forget (t : Triple) (F : R → ℝ≥0∞) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      sampleAt t (move a c (record ha hb x)) (F ∘ Prod.snd) =
        F (move a c (record ha hb x)) := by
  filter_upwards [sub_positive_open ha hb isOpen_univ univ_nonempty] with x hx c
  let μ := (move a c (record ha hb x)).2
  have h : μ univ = stretch a c * (sub_limit ha hb x : Measure B) univ :=
    Measure.smul_apply _ _ _
  have hp : μ univ ≠ 0 := h.symm ▸ mul_ne_zero
    (show stretch a c ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hx.ne'
  have ht : μ univ ≠ ∞ := h.symm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  haveI : IsProbabilityMeasure (DiskDet.Boundary.unitPerimeter μ) := by
    constructor
    rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp ht]
  unfold sampleAt
  change (∫⁻ _w, ∫⁻ _z, ∫⁻ _u, F (move a c (record ha hb x))
    ∂DiskDet.Boundary.unitPerimeter μ ∂DiskDet.Boundary.unitPerimeter μ
    ∂DiskDet.Boundary.unitPerimeter μ) = _
  simp

theorem exponent_change {L : ℝ} (hL : 0 < L) :
    marginal ha hb L * ((ENNReal.ofReal L)⁻¹)^3 =
      ENNReal.ofReal (2 / a) * moment ha hb *
        ENNReal.ofReal (L ^ (-(1 + 2 * boundaryCharge a / a))) := by
  rw [marginal,mul_assoc (_ * moment ha hb),perimeter_exponent ha
    (show boundaryCharge a = 2/a + a/2 from rfl)]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hL,← ENNReal.ofReal_pow (inv_nonneg.mpr hL.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),inv_pow,← Real.rpow_natCast L 3,← Real.rpow_neg hL.le,
    ← Real.rpow_add hL,show (1 - 4/a^2 + -((3:ℕ):ℝ)) = -(2 + 4/a^2) by push_cast; ring]

theorem sample_joint (t : Triple) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ F : Triple × R → ℝ≥0∞, Measurable F →
      (∫⁻ x, sampling a t (record ha hb x) F ∂Pstd) =
      c * ∫⁻ g, ∫⁻ L : ℝ in Ioi 0, ENNReal.ofReal (L ^ (-(1 + 2 * boundaryCharge a / a))) *
        (∫⁻ x, F (g,placed ha hb g x L) ∂sub_tilt ha hb) ∂volume ∂imageHaar t := by
  obtain ⟨c,hc,ht,h⟩ := placed_joint ha hb t
  let b := ENNReal.ofReal (2/a) * moment ha hb
  have hp : 0 < b := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (moment_positive ha hb).ne'
  have hn : b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨c*b,ENNReal.mul_pos hc.ne' hp.ne',ENNReal.mul_ne_top ht hn,?_⟩
  intro F hf
  simp_rw [sampling_eq]
  rw [h _ (divide_meas hf),mul_assoc,← lintegral_const_mul' b _ hn]
  apply congrArg (c * ·)
  apply lintegral_congr
  intro g
  rw [← lintegral_const_mul' b _ hn]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro L hL
  have hi : ((ENNReal.ofReal L)⁻¹)^3 ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hL).ne')
  simp only [divideMarks,invCube,placed_mass,lintegral_const_mul' _ _ hi]
  rw [← mul_assoc,exponent_change ha hb hL,mul_assoc (_ * moment ha hb)]

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLengthMixture -/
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
local instance bCountPalmLengthMixture : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLengthMixture : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLengthMixture : Nonempty B := ⟨unitMark⟩
local instance probPalmLengthMixture : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! Put perimeter first and use the perimeter law of the project. -/
open ModeChange
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem embedded_joint_meas :
    Measurable (fun p : (Triple × ℝ) × Ω => embedded ha hb p.1.1 p.2 p.1.2) := by
  have hm : Measurable (fun p : (Triple × ℝ) × Ω => (p.2,p.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have h' : Measurable (fun p : (Triple × ℝ) × Ω => (p.1.1,rescaled ha hb p.2 p.1.2)) :=
    measurable_fst.fst.prodMk ((rescaled_meas ha hb).comp hm)
  have hv := (view_meas a).comp h'
  simp only [Function.comp_def] at hv
  have h := (attach_meas ha hb).comp hv
  simp only [Function.comp_def] at h
  unfold embedded
  exact h

theorem order_length (t : Triple) (d : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {G : Triple × ℝ → ℝ≥0∞} (hg : Measurable G) :
    c * (∫⁻ g, ∫⁻ L : ℝ in Ioi 0, ENNReal.ofReal (L ^ (-d)) * G (g,L)
      ∂volume ∂imageHaar t) =
    ∫⁻ L, ∫⁻ g, G (g,L) ∂imageHaar t ∂perimeterLaw c.toReal d := by
  have hm : Measurable (fun p : Triple × ℝ => ENNReal.ofReal (p.2 ^ (-d)) * G p) :=
    (measurable_snd.pow_const _).ennreal_ofReal.mul hg
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_const_mul' c _ hc,perimeterLaw,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg.lintegral_prod_left']
  apply lintegral_congr
  intro L
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,Pi.mul_apply,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc,mul_assoc]

theorem positive_lengths (C d : ℝ) : ∀ᵐ L ∂perimeterLaw C d, 0 < L :=
  by
    unfold perimeterLaw
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem probability_radial (t : Triple) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Triple × R → ℝ≥0∞, Measurable F →
      (∫⁻ x, sampling a t (record ha hb x) F ∂Pstd) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (g,placed ha hb g x L) ∂sub_tilt ha hb
        ∂imageHaar t ∂perimeterLaw C (1 + 2 * boundaryCharge a / a) := by
  obtain ⟨c,hc,ht,h⟩ := sample_joint ha hb t
  refine ⟨c.toReal,ENNReal.toReal_pos hc.ne' ht,?_⟩
  intro F hf
  haveI := sub_tilt_probability ha hb
  let G := fun p : Triple × ℝ => ∫⁻ x, F (p.1,embedded ha hb p.1 x p.2) ∂sub_tilt ha hb
  have hg : Measurable G :=
    (hf.comp (measurable_fst.fst.prodMk (embedded_joint_meas ha hb))).lintegral_prod_right'
  have he : ∀ᵐ g ∂imageHaar t, ∀ L : ℝ, 0 < L →
      (∫⁻ x, F (g,placed ha hb g x L) ∂sub_tilt ha hb) = G (g,L) := by
    filter_upwards [placed_eq ha hb t] with g h₁ L hL
    apply lintegral_congr_ae
    filter_upwards [h₁] with x hx
    exact congrArg (fun v => F (g,v)) (hx L hL).symm
  rw [h F hf]
  refine Eq.trans ?_ ((order_length t (1 + 2 * boundaryCharge a / a) ht hg).trans ?_)
  · apply congrArg (c * ·)
    apply lintegral_congr_ae
    filter_upwards [he] with g h₁
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro L hL
    exact congrArg (ENNReal.ofReal (L ^ (-(1 + 2 * boundaryCharge a / a))) * ·) (h₁ L hL)
  · apply lintegral_congr_ae
    filter_upwards [positive_lengths _ _] with L hL
    apply lintegral_congr_ae
    filter_upwards [he] with g h₁
    exact (h₁ L hL).symm

end DiskDet.TripleAction.Palm

end
end
