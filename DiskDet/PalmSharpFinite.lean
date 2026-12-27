import DiskDet.PalmSharpNeighborhood
import DiskDet.RootPotential

/-! ## PalmSharpAffine -/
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
local instance bCountPalmSharpAffine : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpAffine : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpAffine : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpAffine : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem soft_formula (x : Ω) {w : ℂ} (hw : w ∈ D) :
    softCost x w = ENNReal.ofReal (exp (obs w x - 3/4*|obs w x-2*depth w|)) := by
  unfold softCost softTilt bias HalfPlane.tilt
  rw [K_depth hw,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  ring_nf

theorem soft_affine {t u : ℝ} (h : |t-u| ≤ 1) (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    exp (2*t-2*b-2)/4 * (y+(b-2*t)) ≤ exp (y - 3/4*|y-2*u|) := by
  rcases le_total (y+(b-2*t)) 0 with hy|hy
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy).trans (exp_pos _).le
  have he : 2*t-2*b-2+(y+(b-2*t))/4 ≤ y - 3/4*|y-2*u| := by
    rw [abs_le] at h
    rcases le_total 0 (y-2*u) with hu|hu
    · rw [abs_of_nonneg hu]; linarith
    rw [abs_of_nonpos hu]; linarith
  refine le_trans ?_ (exp_le_exp.mpr he)
  rw [exp_add,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((y+(b-2*t))/4)]) (exp_pos _).le

open InnerProductSpace

def probeField (f : ℂ → ℝ) (t b : ℝ) (w : ℂ) :=
  exp (2*t-2*b-2)/4 * (f w + (b-2*t))

theorem probe_harmonic {f : ℂ → ℝ} (hf : HarmonicOnNhd f D) (t b : ℝ) :
    HarmonicOnNhd (probeField f t b) D := by
  have hc : HarmonicOnNhd (fun _ : ℂ => b-2*t) D :=
    fun _ _ => ⟨contDiffAt_const, Filter.Eventually.of_forall (fun x => by
      simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply])⟩
  exact HarmonicOnNhd.const_smul (c := exp (2*t-2*b-2)/4) (hf.add hc)

theorem probe_center (f : ℂ → ℝ) (z : ℂ) (b : ℝ) :
    innerRadius z/2 * (2*π*probeField f (depth z) b z) * (innerRadius z/2) =
      π*exp (-2*b-2)/128 * (f z + (b-2*depth z)) := by
  unfold innerRadius probeField
  rw [show 2*depth z-2*b-2 = depth z+depth z+(-2*b-2) by ring,exp_add,exp_add,exp_neg]
  field_simp
  ring

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpDeep -/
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
local instance bCountPalmSharpDeep : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpDeep : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpDeep : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpDeep : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


open InnerProductSpace
def deep (n : ℕ) := D ∩ {w | (n:ℝ) ≤ depth w}

theorem deep_meas (n : ℕ) : MeasurableSet (deep n) :=
  measurableSet_ball.inter (measurableSet_le measurable_const depth_meas)

def deepCost (x : Ω) (n : ℕ) := (deep n).indicator (softCost x)

theorem deep_meas_cost (x : Ω) (n : ℕ) : Measurable (deepCost x n) :=
  (softCost_meas.comp measurable_prodMk_left).indicator (deep_meas n)

theorem deep_zero {x : Ω} (hx : (∫⁻ w in D, softCost x w) ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ w, deepCost x n w) atTop (𝓝 0) := by
  have hb : (∫⁻ w, D.indicator (softCost x) w) ≠ ∞ := by
    rwa [lintegral_indicator measurableSet_ball]
  have h := tendsto_lintegral_of_dominated_convergence (μ := volume) (f := fun _ => 0)
    (D.indicator (softCost x)) (deep_meas_cost x) (fun n => ae_of_all _ fun w =>
      indicator_le_indicator_of_subset inter_subset_left (fun _ => zero_le _) w ) hb
  rw [lintegral_zero] at h
  apply h
  filter_upwards with w
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (depth w))] with n hn
  exact (indicator_of_notMem (show w ∉ deep n from fun hw => (not_le.mpr hn) hw.2) _).symm

theorem deep_bound {x : Ω} (hx : x ∉ exceptional) (hh : HarmonicOnNhd (field x) D)
    {n : ℕ} {z : ℂ} (hz : z ∈ D) (hn : (n:ℝ)+1 ≤ depth z) {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (π*exp (-2*b-2)/128 * (obs z x + (b-2*depth z))) ≤
      ∫⁻ w, deepCost x n w := by
  have he : HarmonicOnNhd (probeField (field x) (depth z) b) (closedBall z (innerRadius z)) :=
    fun w hw => probe_harmonic hh _ _ w (inner_near hz hw).1
  have hr : 0 < innerRadius z := by unfold innerRadius; positivity
  have hs := polar_lower hr he (deep_meas_cost x n)
  rw [obs_eq hx (mem_ball_zero_iff.mp hz),← probe_center]
  rw [mul_right_comm,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),mul_right_comm]
  apply hs
  intro w hw
  obtain ⟨hd,ht⟩ := inner_near hz hw
  have hw' : w ∈ deep n := ⟨hd,by change (n:ℝ) ≤ depth w; linarith [(abs_le.mp ht).2]⟩
  rw [deepCost,indicator_of_mem hw',soft_formula x hd,obs_eq hx (mem_ball_zero_iff.mp hd)]
  exact ENNReal.ofReal_le_ofReal (soft_affine ht _ hb)

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpUniform -/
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
local instance bCountPalmSharpUniform : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpUniform : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpUniform : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpUniform : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem uniform_descent : ∀ᵐ x ∂Pstd, ∀ b : ℝ, ∃ N : ℕ, ∀ z ∈ D,
    (N:ℝ) ≤ depth z → obs z x < 2*depth z - b := by
  filter_upwards [regular_ae,gaussian_field_ae,soft_finite] with x hx hg hs b
  let c := |b|+1
  have hc : 0 < π*exp (-2*c-2)/128 := by positivity
  obtain ⟨n,hn⟩ := ((deep_zero hs).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc))).exists
  refine ⟨n+1,fun z hz hw => ?_⟩
  push_cast at hw
  have ht := (deep_bound hx hg.2.1 hz hw (show 0 ≤ c by unfold c; positivity)).trans_lt hn
  by_contra! h
  have he : 1 ≤ obs z x + (c-2*depth z) := by unfold c; linarith [le_abs_self b]
  exact ht.not_ge (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc.le he))

theorem exact_depth (j : ℕ) (u : B) : depth (pt j u) = (j:ℝ) := by
  have h := K_depth (show pt j u ∈ D from mem_ball_zero_iff.mpr (pt_lt j u))
  rw [pt_diag] at h
  linarith

theorem uniform_ray : ∀ᵐ x ∂Pstd, ∀ b : ℝ, ∃ N : ℕ, ∀ u : B, ∀ j : ℕ, N ≤ j →
    pathAt u x j < 2*j-b := by
  filter_upwards [uniform_descent] with x hx b
  obtain ⟨N,h⟩ := hx b
  refine ⟨N,fun u j hj => ?_⟩
  simpa only [exact_depth] using h (pt j u) (mem_ball_zero_iff.mpr (pt_lt _ _))
    (by rw [exact_depth]; exact_mod_cast hj)

theorem all_below : ∀ᵐ x ∂Pstd, ∃ N, ∀ u : B, below N (pathAt u x) := by
  filter_upwards [uniform_ray] with x hx
  obtain ⟨N,h⟩ := hx 0
  exact ⟨N,fun u j hj => by simpa only [sub_zero] using (h u j hj).le⟩

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpFirst -/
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
local instance bCountPalmSharpFirst : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpFirst : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpFirst : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpFirst : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem ray_cov (u : B) {i n : ℕ} (h : i ≤ n) : 2*(i:ℝ) ≤ K (pt i u) (pt n u) := by
  have hh : 0 < 1 - radiusAt i * radiusAt n :=
    sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left (r_nonneg _) (r_lt _) (r_lt _).le)
  rw [K,pt,pt,chord,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,u.property,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  have ht := log_le_log hh (sub_le_sub_left (mul_le_mul_of_nonneg_left (r_mono h) (r_nonneg _)) 1)
  rw [← sq,r_time,log_exp] at ht
  linarith

def hitAt (b d : ℝ) (n : ℕ) := {y : Ω | b + d*n < y n ∧ ∀ i < n, y i ≤ b + d*i}

theorem hit_meas (b d : ℝ) (n : ℕ) : MeasurableSet (hitAt b d n) := by
  simp only [hitAt,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) measurable_const)

theorem opposed (b : ℝ) {d : ℝ} (hd : 0 ≤ d) (u : B) (n : ℕ) :
    ENNReal.ofReal (exp (d*b)) * Pstd (pathAt u ⁻¹' hitAt b d n) ≤
      Pstd (pathAt u ⁻¹' hitAt b (-d) n) := by
  have hm : Measurable (pathAt u) := measurable_pi_lambda _ fun _ => obs_meas _
  have h := tilt_test (fun j => pt j u) (fun j => pt_lt j u) (pt_lt n u) (2*d)
    (measurable_one.indicator (hit_meas b d n))
  rw [← setLIntegral_const,← lintegral_indicator (hm (hit_meas b d n)),
    ← lintegral_indicator_one (hm (hit_meas b (-d) n))]
  refine le_trans ?_ (h.le.trans ?_)
  · apply lintegral_mono
    intro x
    change _ ≤ bias _ _ x * (hitAt b d n).indicator 1 (pathAt u x)
    by_cases hx : pathAt u x ∈ hitAt b d n
    · rw [indicator_of_mem (mem_preimage.mpr hx),indicator_of_mem hx,Pi.one_apply,mul_one,
        bias,HalfPlane.tilt,pt_diag]
      have ht : b + d*n < obs (pt n u) x := hx.1
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht.le hd]))
    rw [indicator_of_notMem (mt mem_preimage.mp hx)]
    exact zero_le _
  · apply lintegral_mono
    intro x
    let y := fun i => obs (pt i u) x + 2*d/2 * K (pt i u) (pt n u)
    change (hitAt b d n).indicator 1 y ≤ _
    by_cases hx : y ∈ hitAt b d n
    · have hr : pathAt u x ∈ hitAt b (-d) n := by
        refine ⟨?_,fun i hi => ?_⟩
        · have ht := hx.1
          unfold y at ht
          rw [pt_diag] at ht
          change _ < obs (pt n u) x
          linarith
        · have ht := hx.2 i hi
          unfold y at ht
          change obs (pt i u) x ≤ _
          linarith [mul_le_mul_of_nonneg_left (ray_cov u hi.le) hd]
      rw [indicator_of_mem hx,indicator_of_mem (mem_preimage.mpr hr)]
      exact le_rfl
    rw [indicator_of_notMem hx]
    exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpLower -/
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
local instance bCountPalmSharpLower : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpLower : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpLower : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpLower : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def lineSafe (b d : ℝ) := {y : Ω | ∀ i, y i ≤ b+d*i}

theorem safe_meas (b d : ℝ) : MeasurableSet (lineSafe b d) := by
  simp only [lineSafe,setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) measurable_const

theorem partition_hit (b d : ℝ) (u : B) :
    Pstd (pathAt u ⁻¹' lineSafe b d)ᶜ = ∑' n, Pstd (pathAt u ⁻¹' hitAt b d n) := by
  classical
  have hm : Measurable (pathAt u) := measurable_pi_lambda _ fun _ => obs_meas _
  have hh : (pathAt u ⁻¹' lineSafe b d)ᶜ = ⋃ n, pathAt u ⁻¹' hitAt b d n := by
    ext x
    change (¬ ∀ i, pathAt u x i ≤ b+d*i) ↔ _
    constructor
    · intro h
      push Not at h
      exact mem_iUnion.mpr ⟨Nat.find h,Nat.find_spec h,
        fun i hi => not_lt.mp (Nat.find_min h hi)⟩
    intro h hn
    obtain ⟨n,h⟩ := mem_iUnion.mp h
    exact h.1.not_ge (hn n)
  rw [hh]
  refine measure_iUnion ?_ (fun n => hm (hit_meas _ _ _))
  intro i j h
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with h|h
  · exact hx.1.not_ge (hy.2 i h)
  · exact hy.1.not_ge (hx.2 j h)

theorem ray_lower (b : ℝ) {d : ℝ} (hd : 0 ≤ d) (u : B) :
    ENNReal.ofReal (1-exp (-(d*b))) ≤ Pstd (pathAt u ⁻¹' lineSafe b d) := by
  have h : ENNReal.ofReal (exp (d*b)) * Pstd (pathAt u ⁻¹' lineSafe b d)ᶜ ≤ 1 := by
    rw [partition_hit,← ENNReal.tsum_mul_left]
    exact (ENNReal.tsum_le_tsum (opposed b hd u)).trans
      ((partition_hit b (-d) u).symm.le.trans prob_le_one)
  have he := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_one] at he
  have hm : Measurable (pathAt u) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),exp_neg]
  have hx : (Pstd).real (pathAt u ⁻¹' lineSafe b d)ᶜ ≤ (exp (d*b))⁻¹ := by
    rw [← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact he
  rw [measureReal_compl (hm (safe_meas _ _)),measureReal_def,measure_univ,ENNReal.toReal_one] at hx
  exact sub_le_comm.mp hx

theorem ray_one {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (u : B) :
    ENNReal.ofReal (d/2) ≤ Pstd (pathAt u ⁻¹' lineSafe 1 d) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ray_lower 1 hd u)
  rw [mul_one,exp_neg,← one_div,le_sub_comm,div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp d) (by linarith : 0 ≤ 1-d/2)
  nlinarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpConfined -/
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
local instance bCountPalmSharpConfined : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpConfined : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpConfined : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpConfined : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def confined (b : ℝ) (x : Ω) : Set B := {z | pathAt z x ∈ lineSafe b 2}

theorem confined_joint (b : ℝ) : MeasurableSet {p : Ω × B | p.2 ∈ confined b p.1} :=
  DiskDet.TripleAction.rays.seen_meas (measurable_snd (safe_meas b 2))

theorem confined_meas (b : ℝ) (x : Ω) : MeasurableSet (confined b x) :=
  measurable_prodMk_left (confined_joint b)

def safeRoot (b d : ℝ) := (Prod.snd ⁻¹' lineSafe b d).indicator (1 : B × Ω → ℝ≥0∞)

theorem safeRoot_meas (b d : ℝ) : Measurable (safeRoot b d) :=
  measurable_one.indicator (measurable_snd (safe_meas b d))

theorem safeRoot_mean (b d : ℝ) (z : B) :
    (∫⁻ x, safeRoot b d (DiskDet.TripleAction.rays.seen (x,z)) ∂Pstd) = Pstd (pathAt z ⁻¹' lineSafe b d) := by
  have hm : Measurable (pathAt z) := measurable_pi_lambda _ fun _ => obs_meas _
  rw [← lintegral_indicator_one (hm (safe_meas b d))]
  exact lintegral_congr fun x => by
    by_cases h : pathAt z x ∈ lineSafe b d
    · exact (indicator_of_mem (show DiskDet.TripleAction.rays.seen (x,z) ∈ Prod.snd ⁻¹' lineSafe b d from h) _).trans
        (indicator_of_mem (mem_preimage.mpr h) (1 : Ω → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (show DiskDet.TripleAction.rays.seen (x,z) ∉ Prod.snd ⁻¹' lineSafe b d from h) _).trans
        (indicator_of_notMem (show x ∉ pathAt z ⁻¹' lineSafe b d from h) _).symm

theorem confined_clear (b : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2)
    (hr : r ∈ Icc (0:ℝ) 1) (x : Ω) (μ : Measure B) :
    (∫⁻ z, safeRoot b (2-a) (DiskDet.TripleAction.rays.cleared a r (x,z)) ∂μ) ≤ μ (confined (b+4) x) := by
  rw [← lintegral_indicator_one (confined_meas _ _)]
  apply lintegral_mono
  intro z
  dsimp only [safeRoot]
  by_cases h : DiskDet.TripleAction.rays.cleared a r (x,z) ∈ Prod.snd ⁻¹' lineSafe b (2-a)
  · have hc : z ∈ confined (b+4) x := by
      intro j
      have hj : pathAt z x j - a/2 * K (pt j z) (ray r z) ≤ b + (2-a)*j := h j
      nlinarith [mul_le_mul_of_nonneg_left (ray_time hr j z z) ha]
    rw [indicator_of_mem hc,indicator_of_mem h]
    exact le_rfl
  rw [indicator_of_notMem h]
  exact zero_le _

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpFloor -/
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
local instance bCountPalmSharpFloor : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpFloor : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpFloor : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpFloor : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem confined_lower {a : ℝ} (ha : 0 < a) (hb : a < 2) (b : ℝ) :
    ENNReal.ofReal (1-exp (-((2-a)*b))) ≤
      ∫⁻ x, (sub_limit ha hb x : Measure B) (confined (b+4) x) ∂Pstd := by
  refine le_trans ?_ (lintegral_mono (μ := Pstd)
    (fun x => confined_clear b ha.le hb.le ⟨zero_le_one,le_rfl⟩ x (sub_limit ha hb x)))
  rw [DiskDet.TripleAction.rays.rooted_integral ha hb (safeRoot_meas _ _)]
  refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (1-exp (-((2-a)*b))) ∂mCircle)
    (by simp) (lintegral_mono ?_)
  intro z
  dsimp only
  rw [safeRoot_mean]
  exact ray_lower b (sub_nonneg.mpr hb.le) z

theorem confined_scaled {a : ℝ} (ha : 0 < a) (hb : a < 2) (h : 1 ≤ a) :
    ENNReal.ofReal (1/4) ≤
      ∫⁻ x, (scaledChaos ha hb x : Measure B) (confined 5 x) ∂Pstd := by
  have hp := sub_pos.mpr hb
  change _ ≤ ∫⁻ x, (criticalScale a:ℝ≥0∞) * (sub_limit ha hb x : Measure B) (confined 5 x) ∂Pstd
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,show (5:ℝ) = 1+4 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (confined_lower ha hb 1) (zero_le _))
  rw [show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ← ENNReal.ofReal_mul (by positivity),mul_one,exp_neg,← one_div,div_mul_eq_mul_div]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity),one_mul,le_sub_comm,div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (2-a))
    (by linarith : 0 ≤ 1-1/4*(2*(2-a)))
  nlinarith

theorem confined_radial {a r : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hr : r ∈ Irad) (b : ℝ) :
    ENNReal.ofReal (1-exp (-((2-a)*b))) ≤
      ∫⁻ x, (cutoff a r hr x : Measure B) (confined (b+4) x) ∂Pstd := by
  refine le_trans ?_ (lintegral_mono (μ := Pstd)
    (fun x => confined_clear b ha hb ⟨hr.1,hr.2.le⟩ x (cutoff a r hr x)))
  rw [DiskDet.TripleAction.rays.rooted_cutoff a hr (safeRoot_meas _ _),
    lintegral_prod_symm (fun p => safeRoot b (2-a) (DiskDet.TripleAction.rays.seen p)) ((safeRoot_meas b (2-a)).comp DiskDet.TripleAction.rays.seen_meas).aemeasurable]
  refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (1-exp (-((2-a)*b))) ∂mCircle)
    (by simp) (lintegral_mono ?_)
  intro z
  dsimp only
  rw [safeRoot_mean]
  exact ray_lower b (sub_nonneg.mpr hb) z

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpGlobal -/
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
local instance bCountPalmSharpGlobal : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpGlobal : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpGlobal : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpGlobal : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem global_barrier : ∀ᵐ x ∂Pstd, ∃ m : ℕ, ∀ z ∈ D,
    obs z x ≤ 2*depth z + m := by
  filter_upwards [uniform_descent,regular_ae,gaussian_field_ae] with x hx hr hg
  obtain ⟨N,h⟩ := hx 0
  have hc : ContinuousOn (field x) (closedBall (0:ℂ) (radiusAt N)) :=
    fun w hw => (hg.2.1 w (closedBall_subset_ball (r_lt N) hw)).1.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) (radiusAt N)).bddAbove_image hc
  obtain ⟨m,hm⟩ := exists_nat_gt C
  refine ⟨m,fun z hz => ?_⟩
  rcases lt_or_ge (depth z) (N:ℝ) with he|he
  · have hz' : z ∈ closedBall (0:ℂ) (radiusAt N) :=
      ball_subset_closedBall (mem_ball_zero_iff.mpr ((depth_lt_iff hz N).mp he))
    have hf : field x z ≤ C := hC (mem_image_of_mem _ hz')
    rw [obs_eq hr (mem_ball_zero_iff.mp hz)]
    linarith [depth_nonneg hz]
  linarith [h z hz he,Nat.cast_nonneg (α := ℝ) m]

theorem confined_full : ∀ᵐ x ∂Pstd, ∃ m : ℕ, ∀ b : ℝ, (m:ℝ) ≤ b →
    confined b x = univ := by
  filter_upwards [global_barrier] with x hx
  obtain ⟨m,hm⟩ := hx
  refine ⟨m,fun b hb => eq_univ_of_forall (fun u j => ?_)⟩
  have h := hm (pt j u) (mem_ball_zero_iff.mpr (pt_lt _ _))
  rw [exact_depth] at h
  unfold pathAt
  linarith

theorem held_eventually : ∀ᵐ x ∂Pstd, ∀ᶠ N in atTop, ∀ a r : ℝ, ∀ u : B,
    held N a r u x = approx a r u x := by
  filter_upwards [all_below] with x hx
  obtain ⟨n,h⟩ := hx
  filter_upwards [eventually_ge_atTop n] with N hN a r u
  exact if_pos (show below N (pathAt u x) from fun j hj => h u j (hN.trans hj))

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpReverse -/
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
local instance bCountPalmSharpReverse : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpReverse : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpReverse : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpReverse : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


theorem reverse_compare (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64) (y : Ω) :
    HalfPlane.tilt (-d/2) (2*n) (y n) * paid m n (perturb u n d y) ≤
    HalfPlane.tilt (d/2) (2*n) (y n) * paid m n (perturb u n (-d) y) +
      ENNReal.ofReal (128*d) * wallCost m n y := by
  by_cases h : 0 < loss m n (perturb u n d y)
  · have hw := loss_wall u (show |d| ≤ 1 by rw [abs_of_nonneg hd]; linarith) h
    have hy : 0 ≤ y n := by
      have he := hw.1
      unfold fence at he
      linarith [slack_nonneg n,Nat.cast_nonneg (α := ℝ) m]
    have hl : loss m n (perturb u n d y) ≤ loss m n (perturb u n (-d) y) + 10*d := by
      apply loss_compare (by positivity) _ _ _ (by rw [perturb_end,perturb_end])
      intro i hi
      have h₁ := perturb_bound u hi.le d y
      have h₂ := perturb_bound u hi.le (-d) y
      rw [abs_of_nonneg hd] at h₁
      rw [abs_neg,abs_of_nonneg hd] at h₂
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
    unfold HalfPlane.tilt paid wallCost
    rw [indicator_of_mem hw,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (loss_pos _ _ _)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : exp (-d/2 * y n - (-d/2)^2*(2*n)/2) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg (-d/2)) (Nat.cast_nonneg (α := ℝ) n)])
    have he' : exp (-d/2 * y n - (-d/2)^2*(2*n)/2) ≤ exp (d/2 * y n - (d/2)^2*(2*n)/2) :=
      exp_le_exp.mpr (by nlinarith)
    have ht := mul_le_mul_of_nonneg_right he' (loss_pos m n (perturb u n (-d) y))
    have ha := mul_le_mul_of_nonneg_left hl (exp_pos (-d/2 * y n - (-d/2)^2*(2*n)/2)).le
    have hb := mul_le_mul_of_nonneg_right he hd
    have hc := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (div_nonneg hy (by norm_num : (0:ℝ) ≤ 64))) hd
    linarith
  · rw [paid,ENNReal.ofReal_of_nonpos (le_of_not_gt h),mul_zero]
    exact zero_le _

theorem reverse_loss (u : B) (m n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/64) :
    (∫⁻ x, paid m n (drift (-d) (readAt u x)) ∂Pstd) ≤
    (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd) +
      ENNReal.ofReal (128*d) * expense u m n := by
  rw [drift_obs u m n (-d),drift_obs u m n d,neg_neg,expense,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h₀ : Measurable (fun y : Ω => exp (y n / 64)) := by fun_prop
  have h : Measurable (fun x => ENNReal.ofReal (128*d) * wallCost m n (readAt u x)) :=
    measurable_const.mul ((h₀.ennreal_ofReal.indicator
      (wall_meas m n)).comp (readAt_meas u))
  rw [← lintegral_add_right _ h]
  exact lintegral_mono (fun x => reverse_compare u m n hd hd' _)


end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpFlux -/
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
local instance bCountPalmSharpFlux : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpFlux : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpFlux : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpFlux : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def flux (u : B) (m n : ℕ) (d : ℝ) :=
  (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd).toReal

def changeRate (u : B) (m n : ℕ) (d : ℝ) :=
  (flux u m n d - flux u m n (-d)) / d

theorem residue_finite (u : B) (m n : ℕ) (d : ℝ) : residue u m d n ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (residue_le _ _ _ _)

theorem paid_finite (u : B) (m n : ℕ) (d : ℝ) :
    (∫⁻ x, paid m n (drift d (readAt u x)) ∂Pstd) ≠ ∞ := by
  have h := residue_finite u m n d
  rw [residue_split] at h
  exact (ENNReal.add_ne_top.mp h).2

theorem flux_split (u : B) (m n : ℕ) (d : ℝ) :
    (residue u m d n).toReal = (residue u m d (n+1)).toReal + flux u m n d := by
  rw [residue_split,ENNReal.toReal_add (residue_finite _ _ _ _) (paid_finite _ _ _ _)]
  rfl

theorem expense_finite (u : B) (m n : ℕ) : expense u m n ≠ ∞ := by
  obtain ⟨C,hf,h⟩ := expenses m
  exact ne_top_of_le_ne_top hf ((Finset.single_le_sum (f := expense u m) (fun _ _ => zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (h u _))

theorem expense_sum (u : B) (m : ℕ) : Summable (fun n => 128 * (expense u m n).toReal) := by
  obtain ⟨C,hf,h⟩ := expenses m
  apply Summable.mul_left
  apply summable_of_sum_range_le (fun _ => ENNReal.toReal_nonneg) (c := C.toReal)
  intro n
  rw [← ENNReal.toReal_sum (fun _ _ => expense_finite _ _ _)]
  exact ENNReal.toReal_mono hf (h u n)

theorem rate_bound (u : B) (m n : ℕ) {d : ℝ} (hd : 0 < d) (hh : d ≤ 1/64) :
    ‖changeRate u m n d‖ ≤ 128 * (expense u m n).toReal := by
  have ha := ENNReal.add_ne_top.mpr ⟨paid_finite u m n (-d),
    ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 128*d)) (expense_finite u m n)⟩
  have hb := ENNReal.add_ne_top.mpr ⟨paid_finite u m n d,
    ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 128*d)) (expense_finite u m n)⟩
  have h := ENNReal.toReal_mono ha (loss_inequality u m n hd.le hh)
  have h' := ENNReal.toReal_mono hb (reverse_loss u m n hd.le hh)
  rw [ENNReal.toReal_add (paid_finite _ _ _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (expense_finite _ _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h h'
  rw [Real.norm_eq_abs,changeRate,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  unfold flux
  constructor <;> linarith

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpPiece -/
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
local instance bCountPalmSharpPiece : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpPiece : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpPiece : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpPiece : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def linearNear (f : ℝ → ℝ) := ∃ a : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), f d = f 0 + a*d

theorem linearNear.order {f g : ℝ → ℝ} (hf : linearNear f) (hg : linearNear g) :
    (f 0 ≤ g 0 ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), f d ≤ g d) ∨
    (g 0 ≤ f 0 ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), g d ≤ f d) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have ht (v c : ℝ) : Tendsto (fun d => v+c*d) (𝓝[>] (0:ℝ)) (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).add
      ((show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul c)
  rcases lt_trichotomy (f 0) (g 0) with h|h|h
  · left
    refine ⟨h.le,?_⟩
    filter_upwards [ha,hb,(ht _ a).eventually_lt (ht _ b) h] with d h₁ h₂ h₃
    exact h₁.le.trans (h₃.le.trans h₂.ge)
  · rcases le_total a b with he|he
    · left
      refine ⟨h.le,?_⟩
      filter_upwards [ha,hb,self_mem_nhdsWithin] with d h₁ h₂ h₃
      linarith [mul_le_mul_of_nonneg_right he (le_of_lt (show 0 < d from h₃))]
    right
    refine ⟨h.ge,?_⟩
    filter_upwards [ha,hb,self_mem_nhdsWithin] with d h₁ h₂ h₃
    linarith [mul_le_mul_of_nonneg_right he (le_of_lt (show 0 < d from h₃))]
  right
  refine ⟨h.le,?_⟩
  filter_upwards [ha,hb,(ht _ b).eventually_lt (ht _ a) h] with d h₁ h₂ h₃
  exact h₂.le.trans (h₃.le.trans h₁.ge)

theorem linearNear.min {f g : ℝ → ℝ} (hf : linearNear f) (hg : linearNear g) :
    linearNear (fun d => min (f d) (g d)) := by
  rcases hf.order hg with ⟨h,h'⟩|⟨h,h'⟩
  · obtain ⟨a,ha⟩ := hf
    refine ⟨a,?_⟩
    filter_upwards [ha,h'] with d hd he
    rw [min_eq_left he,min_eq_left h,hd]
  obtain ⟨a,ha⟩ := hg
  refine ⟨a,?_⟩
  filter_upwards [ha,h'] with d hd he
  rw [min_eq_right he,min_eq_right h,hd]

theorem linearNear.max {f g : ℝ → ℝ} (hf : linearNear f) (hg : linearNear g) :
    linearNear (fun d => max (f d) (g d)) := by
  rcases hf.order hg with ⟨h,h'⟩|⟨h,h'⟩
  · obtain ⟨a,ha⟩ := hg
    refine ⟨a,?_⟩
    filter_upwards [ha,h'] with d hd he
    rw [max_eq_right he,max_eq_right h,hd]
  obtain ⟨a,ha⟩ := hf
  refine ⟨a,?_⟩
  filter_upwards [ha,h'] with d hd he
  rw [max_eq_left he,max_eq_left h,hd]

theorem linear_alive (m n : ℕ) (y : Ω) (c : ℝ) :
    linearNear (fun d => alive m (drift (c*d) y) n) := by
  have h (a : ℝ) : linearNear (fun _ => a) := ⟨0,by simp⟩
  induction n with
  | zero => exact h 1
  | succ n ih =>
    refine ih.min ((h 0).max ?_)
    refine ⟨-c*n,Eventually.of_forall fun d => ?_⟩
    dsimp only [drift]
    ring

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSharpFinite -/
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
local instance bCountPalmSharpFinite : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSharpFinite : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSharpFinite : Nonempty B := ⟨unitMark⟩
local instance probPalmSharpFinite : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real


def finiteSlope (m n : ℕ) (y : Ω) (d : ℝ) :=
  (alive m (drift (-d) y) n - alive m (drift d y) n) / d

theorem finiteSlope_limit (m n : ℕ) (y : Ω) :
    ∃ v : ℝ, Tendsto (finiteSlope m n y) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨a,ha⟩ := linear_alive m n y (-1)
  obtain ⟨b,hb⟩ := linear_alive m n y 1
  simp only [neg_one_mul,neg_zero,one_mul] at ha hb
  refine ⟨a-b,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin] with d h₁ h₂ h₃
  have hd : 0 < d := h₃
  rw [finiteSlope,h₁,h₂,eq_div_iff hd.ne']
  ring

theorem finiteSlope_bound (m n : ℕ) (y : Ω) {d : ℝ} (hd : 0 < d) :
    ‖finiteSlope m n y d‖ ≤ 2*n := by
  rw [Real.norm_eq_abs,finiteSlope,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  constructor
  · have he : alive m (drift d y) n ≤ alive m (drift (-d) y) n := by
      apply alive_order
      intro i _
      unfold drift
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
  rw [sub_le_iff_le_add']
  apply alive_compare (by positivity)
  intro i hi
  unfold drift
  nlinarith [show (i:ℝ) < n by exact_mod_cast hi]

def quotient (u : B) (m n : ℕ) (d : ℝ) :=
  ((residue u m (-d) n).toReal - (residue u m d n).toReal)/d

theorem alive_read (u : B) (m n : ℕ) (d : ℝ) :
    Measurable (fun x => alive m (drift d (readAt u x)) n) :=
  (alive_meas m n).comp (measurable_pi_lambda _ fun _ => (obs_meas _).add_const _)

theorem alive_int (u : B) (m n : ℕ) (d : ℝ) :
    Integrable (fun x => alive m (drift d (readAt u x)) n) Pstd := by
  refine (integrable_const (1:ℝ)).mono' (alive_read u m n d).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (alive_pos _ _ _)]
  exact alive_le _ _ _

theorem quotient_limit (u : B) (m n : ℕ) :
    ∃ v : ℝ, Tendsto (quotient u m n) (𝓝[>] 0) (𝓝 v) := by
  choose f hf using finiteSlope_limit m n
  have he (d : ℝ) : (residue u m d n).toReal =
      ∫ x, alive m (drift d (readAt u x)) n ∂Pstd := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => alive_pos _ _ _)
      (alive_read u m n d).aestronglyMeasurable]
    rfl
  have hq : quotient u m n = fun d => ∫ x, finiteSlope m n (readAt u x) d ∂Pstd := by
    ext d
    unfold quotient finiteSlope
    rw [integral_div,integral_sub (alive_int u m n (-d)) (alive_int u m n d),he,he]
  rw [hq]
  refine ⟨∫ x, f (readAt u x) ∂Pstd,
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2*(n:ℝ)) ?_ ?_
      (integrable_const _) (ae_of_all _ fun _ => hf _)⟩
  · exact Eventually.of_forall fun d =>
      (((alive_read u m n (-d)).sub (alive_read u m n d)).div_const d).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact ae_of_all _ fun _ => finiteSlope_bound _ _ _ hd

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
