import DiskDet.PalmOrbitFactor
import DiskDet.CircleProcessLaw
import DiskDet.PalmOrbitBarrier
import DiskDet.LocalBoundary

/-! ## PalmOrbitTilt -/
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
local instance bCountPalmOrbitTilt : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitTilt : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitTilt : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitTilt : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem series_obs (x : Ω) (w : ℂ) : series x w = obs w x := rfl

theorem K_depth {w : ℂ} (hw : w ∈ D) : K w w = 2 * depth w := by
  rw [diagonal (mem_ball_zero_iff.mp hw),depth]; ring

def orbitWindow (z : HarmonicSample) (w : ℂ) :=
  ENNReal.ofReal (Real.exp (-(obs w z.1 / 2 + z.2 - depth w)^2))

theorem section_meas {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X → Y → Z} (hf : Measurable (Function.uncurry f)) (x : X) :
    Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)

theorem orbitWindow_meas (z : HarmonicSample) : Measurable (orbitWindow z) := by
  have h : Measurable (fun w => obs w z.1) :=
    section_meas series_meas z.1
  unfold orbitWindow
  exact (((((h.div_const _).add_const _).sub depth_meas).pow_const 2).neg.exp).ennreal_ofReal

theorem critical_area_iff (A : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) ↔
      ∀ᵐ z ∂harmonicSource 2, (∫⁻ w, orbitWindow z w ∂hypArea) ≠ ∞ := by
  rw [critical_gaussian_iff A hp]
  apply eventually_congr
  filter_upwards with z
  rw [← center_finite_iff (orbitWindow_meas z)]
  simp only [centerMass,orbitWindow,levelAt,series_obs,depth,sub_neg_eq_add]

def tilted (w : ℂ) (x : Ω) :=
  bias 2 w x * ENNReal.ofReal (Real.exp (-|obs w x - K w w|))

def diskCost (x : Ω) (w : ℂ) := ENNReal.ofReal (Real.exp (depth w)) * tilted w x

theorem diskCost_meas : Measurable (Function.uncurry diskCost) := by
  have ho : Measurable (fun p : Ω × ℂ => obs p.2 p.1) := series_meas
  have hk : Measurable (fun w => K w w) := by unfold K; fun_prop
  have hq : Measurable (fun p : Ω × ℂ => K p.2 p.2) := hk.comp measurable_snd
  exact (depth_meas.comp measurable_snd).exp.ennreal_ofReal.mul
    ((((measurable_const.mul ho).sub ((measurable_const.mul hq).div_const _)).exp.ennreal_ofReal).mul
      (ho.sub hq).abs.neg.exp.ennreal_ofReal)

theorem window_bound (d c : ℝ) :
    -(d/2+c)^2 ≤ 8 + c^2 + d - |d| := by
  rw [sub_eq_add_neg _ |d|]
  rcases le_total d 0 with h|h
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (d/2+2*c),sq_nonneg (d+8)]
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (d/2+c),sq_nonneg c]

theorem orbit_le_cost (z : HarmonicSample) {w : ℂ} (hw : w ∈ D) :
    areaWeight w * orbitWindow z w ≤
      ENNReal.ofReal (Real.exp (8 + z.2^2)) * diskCost z.1 w := by
  unfold areaWeight orbitWindow diskCost tilted bias HalfPlane.tilt
  rw [K_depth hw]
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith [window_bound (obs w z.1 - 2 * depth w) z.2]

theorem critical_of_cost (A : SmoothBasis) {p : ℝ} (hp : 0 < p)
    (hc : ∀ᵐ x ∂Pstd, (∫⁻ w in D, diskCost x w) ≠ ∞) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) := by
  apply (critical_area_iff A hp).mpr
  haveI : SFinite (TwoCharge.constantLaw 2) := by unfold TwoCharge.constantLaw; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc]
    with z hz
  rw [hypArea,lintegral_withDensity_eq_lintegral_mul _ area_meas (orbitWindow_meas z)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
    (r := Real.exp (8 + z.2^2))) hz) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_ball (fun _ hw => orbit_le_cost z hw)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitBallot -/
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
local instance bCountPalmOrbitBallot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitBallot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitBallot : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitBallot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- The tilted test will only need a centered family of Gaussian inequalities. -/
def ballot (u : B) (w : ℂ) (n m : ℕ) : Set Ω :=
  {x | |obs w x| ≤ slack n ∧
    ∀ j ≤ n, obs (nearProbe u j) x ≤ slack n + m + 4}

def probeList (u : B) (w : ℂ) : ℕ → ℂ
  | 0 => w
  | j+1 => nearProbe u j

def ballotSet (n m : ℕ) : Set Ω :=
  {y | |y 0| ≤ slack n ∧ ∀ j ≤ n, y (j+1) ≤ slack n + m + 4}

theorem ballotSet_meas (n m : ℕ) : MeasurableSet (ballotSet n m) := by
  simp only [ballotSet,setOf_and,setOf_forall]
  refine (measurableSet_le (measurable_pi_apply _).abs measurable_const).inter ?_
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

def compensated (u : B) (w : ℂ) (x : Ω) (i : ℕ) :=
  obs (probeList u w i) x - K (probeList u w i) w

theorem compensated_meas (u : B) (w : ℂ) : Measurable (compensated u w) :=
  measurable_pi_lambda _ (fun _ => (obs_meas _).sub measurable_const)

theorem compensated_law (u : B) {w : ℂ} (hw : w ∈ D) (n m : ℕ) :
    (∫⁻ x in compensated u w ⁻¹' ballotSet n m, bias 2 w x ∂Pstd) =
      Pstd (ballot u w n m) := by
  have hi : ∀ j, ‖probeList u w j‖ < 1 := by
    rintro (_|j)
    · exact mem_ball_zero_iff.mp hw
    · exact nearProbe_lt u j
  have he := process_tilt (probeList u w) hi (mem_ball_zero_iff.mp hw) 2
  rw [← withDensity_apply _ (compensated_meas u w (ballotSet_meas n m)),
    ← Measure.map_apply (compensated_meas u w) (ballotSet_meas n m)]
  norm_num only [div_self (two_ne_zero : (2:ℝ) ≠ 0),one_mul] at he
  unfold compensated
  rw [he,Measure.map_apply (measurable_pi_lambda _ (fun _ => obs_meas _)) (ballotSet_meas n m)]
  rfl

theorem barrier_shift (u : B) {w : ℂ} {n m : ℕ}
    (hw : w ∈ shell n) (he : w = ray ‖w‖ u)
    {x : Ω} (hx : x ∈ goodGrid m) (ht : |obs w x - K w w| ≤ slack n) :
    compensated u w x ∈ ballotSet n m := by
  refine ⟨ht,fun j hj => ?_⟩
  have hl : radiusAt j ≤ ‖w‖ := by
    rw [← not_lt,← depth_lt_iff hw.1]
    exact not_lt.mpr ((Nat.cast_le.mpr hj).trans hw.2.1)
  have hk := nearProbe_K u (norm_nonneg w) (mem_ball_zero_iff.mp hw.1) hl
  rw [← he] at hk
  have hg : obs (nearProbe u j) x ≤ 2*j + slack j + (m:ℝ) :=
    hx j ⟨gridIndex j u,grid_lt j u⟩
  change obs (nearProbe u j) x - K (nearProbe u j) w ≤ _
  linarith [slack_mono hj]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCompensation -/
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
local instance bCountPalmOrbitCompensation : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCompensation : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCompensation : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCompensation : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem tilted_estimate (m : ℕ) (u : B) {w : ℂ} {n : ℕ}
    (hw : w ∈ shell n) (he : w = ray ‖w‖ u) :
    (∫⁻ x in goodGrid m, tilted w x ∂Pstd) ≤
      Pstd (ballot u w n m) + ENNReal.ofReal (Real.exp (-slack n)) := by
  let E := compensated u w ⁻¹' ballotSet n m
  have hE : MeasurableSet E := compensated_meas u w (ballotSet_meas n m)
  let b := ENNReal.ofReal (Real.exp (-slack n))
  let f := fun x => E.indicator (bias 2 w) x + b * bias 2 w x
  have hf : Measurable f := ((bias_meas _ _).indicator hE).add (measurable_const.mul (bias_meas _ _))
  calc
    _ ≤ ∫⁻ x in goodGrid m, f x ∂Pstd := by
      apply setLIntegral_mono hf
      intro x hx
      by_cases ht : |obs w x - K w w| ≤ slack n
      · unfold f
        refine le_trans ?_ (le_add_right (le_refl _))
        rw [indicator_of_mem (show x ∈ E from barrier_shift u hw he hx ht)]
        exact mul_le_of_le_one_right (zero_le _) (ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
      · unfold f
        refine le_trans ?_ (le_add_left (le_refl _))
        rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (neg_le_neg (not_le.mp ht).le))) (zero_le _)
    _ ≤ ∫⁻ x, f x ∂Pstd := setLIntegral_le_lintegral _ _
    _ = _ := by
      unfold f
      rw [lintegral_add_left ((bias_meas _ _).indicator hE),lintegral_indicator hE,
        lintegral_const_mul _ (bias_meas _ _),bias_unit (mem_ball_zero_iff.mp hw.1),mul_one]
      exact congrArg (fun q => q + b) (compensated_law u hw.1 n m)

theorem pick_ray (w : ℂ) : ∃ u : B, w = ray ‖w‖ u := by
  refine ⟨point w.arg,?_⟩
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitSum -/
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
local instance bCountPalmOrbitSum : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitSum : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitSum : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitSum : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem cost_shell {G : Set Ω} {n : ℕ} {a : ℝ≥0∞}
    (h : ∀ w ∈ shell n, (∫⁻ x in G, tilted w x ∂Pstd) ≤ a) :
    (∫⁻ x in G, ∫⁻ w in shell n, diskCost x w ∂volume ∂Pstd) ≤
      ENNReal.ofReal (Real.exp 1 * Real.pi) * a := by
  rw [lintegral_lintegral_swap diskCost_meas.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in shell n, ENNReal.ofReal (Real.exp ((n:ℝ)+1)) * a := by
      apply setLIntegral_mono' (shell_meas n)
      intro w hw
      unfold diskCost
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw.2.2.le)) (h w hw) (zero_le _) (zero_le _)
    _ ≤ ∫⁻ _ in band n, ENNReal.ofReal (Real.exp ((n:ℝ)+1)) * a :=
      lintegral_mono_set (shell_band n)
    _ = _ := by
      rw [setLIntegral_const, band_volume,mul_right_comm,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← mul_assoc,← Real.exp_add,
        show (n:ℝ)+1+ -n = 1 by ring]

theorem cost_ae_on {G : Set Ω} {a : ℕ → ℝ≥0∞} (ha : (∑' n, a n) ≠ ∞)
    (h : ∀ n, ∀ w ∈ shell n, (∫⁻ x in G, tilted w x ∂Pstd) ≤ a n) :
    ∀ᵐ x ∂(Pstd).restrict G, (∫⁻ w in D, diskCost x w) ≠ ∞ := by
  have ht : (∫⁻ x in G, ∫⁻ w in D, diskCost x w ∂volume ∂Pstd) ≠ ∞ := by
    rw [shell_cover]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono (fun x => lintegral_iUnion_le shell (diskCost x)))
    rw [lintegral_tsum (fun i => (Measurable.lintegral_prod_right
      (ν := volume.restrict (shell i)) diskCost_meas).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => cost_shell (h n))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  exact (ae_lt_top (Measurable.lintegral_prod_right diskCost_meas) ht).mono fun _ hx => hx.ne

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitCriterionGrid -/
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
local instance bCountPalmOrbitCriterionGrid : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitCriterionGrid : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitCriterionGrid : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitCriterionGrid : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

/-- Reduction for the critical law. The remaining probability bound concerns
the centered harmonic series itself. The constants may depend on the
integer barrier offset, but the summable bounds must be uniform in the
angle and in the point's depth within each shell. -/
theorem critical_of_ballot (A : SmoothBasis) {p : ℝ} (hp : 0 < p)
    (hb : ∀ m : ℕ, ∃ a : ℕ → ℝ≥0∞, (∑' n, a n) ≠ ∞ ∧
      ∀ n, ∀ w ∈ shell n, ∀ u : B, w = ray ‖w‖ u → Pstd (ballot u w n m) ≤ a n) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) := by
  have ha (m : ℕ) : ∀ᵐ x ∂Pstd, x ∈ goodGrid m → (∫⁻ w in D, diskCost x w) ≠ ∞ := by
    obtain ⟨a,hs,he⟩ := hb m
    rw [← ae_restrict_iff' (goodGrid_meas m)]
    apply cost_ae_on (a := fun n => a n + ENNReal.ofReal (Real.exp (-slack n)))
    · rw [ENNReal.tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hs,slack_sum.tsum_ofReal_ne_top⟩
    intro n w hw
    obtain ⟨u,hu⟩ := pick_ray w
    exact (tilted_estimate m u hw hu).trans (add_le_add_right (he n w hw u hu) _)
  apply critical_of_cost A hp
  filter_upwards [ae_all_iff.mpr ha,goodGrid_ae] with x hx hg
  obtain ⟨m,hm⟩ := hg
  exact hx m hm

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitWalkError -/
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
local instance bCountPalmOrbitWalkError : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitWalkError : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitWalkError : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitWalkError : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def errorSet (X : ℕ → Ω → ℝ) (n : ℕ) :=
  ⋃ j : Fin (n+1), {x | tolerance n < |X j x|}

def totalRate (n : ℕ) := (↑(n+1) : ℝ≥0∞) * errorRate n

theorem errorSet_est {X : ℕ → Ω → ℝ} {n : ℕ}
    (h : ∀ j ≤ n, Pstd {x | tolerance n < |X j x|} ≤ errorRate n) :
    Pstd (errorSet X n) ≤ totalRate n := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun j _ => h j.val (Nat.le_of_lt_succ j.isLt))) ?_
  simp [totalRate,nsmul_eq_mul]

theorem outside_error {X : ℕ → Ω → ℝ} {n : ℕ} {x : Ω} (hx : x ∉ errorSet X n)
    {j : ℕ} (hj : j ≤ n) : |X j x| ≤ tolerance n :=
  not_lt.mp fun h => hx (mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,h⟩)

def radialError (u : B) (n j : ℕ) (x : Ω) := obs (pt j u) x - walk u n j x
def angleError (u : B) (j : ℕ) (x : Ω) := obs (nearProbe u j) x - obs (pt j u) x

theorem radial_error (u : B) (n : ℕ) :
    Pstd (errorSet (radialError u n) n) ≤ totalRate n := by
  apply errorSet_est
  intro j hj
  obtain ⟨t,ht,he⟩ := walk_error_law u hj
  exact gauss_error (by linarith : t ≤ 26) he n

theorem angle_error (u : B) (n : ℕ) :
    Pstd (errorSet (angleError u) n) ≤ totalRate n := by
  apply errorSet_est
  intro j _
  refine gauss_error ?_ (obs_sub_law (nearProbe_lt u j) (pt_lt j u)) n
  have h : 2*(j:ℝ)-4 ≤ K (nearProbe u j) (pt j u) :=
    nearProbe_K u (r_nonneg j) (r_lt j) le_rfl
  unfold nearProbe gridRead at *
  rw [pt_diag,pt_diag]
  linarith

theorem last_error (u : B) {n : ℕ} {w : ℂ} (hw : w ∈ shell n) (he : w = ray ‖w‖ u) :
    Pstd {x | tolerance n < |obs w x - obs (pt n u) x|} ≤ totalRate n := by
  have hl : radiusAt n ≤ ‖w‖ := by
    rw [← not_lt,← depth_lt_iff hw.1]
    exact not_lt.mpr hw.2.1
  have hh : K (pt n u) (pt n u) ≤ K w (pt n u) := by
    rw [kernel_symm (pt n u) w,he,K,K,pt,ray,chord,chord]
    apply mul_le_mul_of_nonpos_left _ (by norm_num)
    have hp : radiusAt n * ‖w‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left
      (r_nonneg _) (r_lt _) (mem_ball_zero_iff.mp hw.1).le
    have hq : radiusAt n * radiusAt n < 1 := mul_lt_one_of_nonneg_of_lt_one_left
      (r_nonneg _) (r_lt _) (r_lt _).le
    rw [← one_sub_mul,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_sub,norm_mul,norm_mul,u.property,mul_one,mul_one,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hp),abs_of_pos (sub_pos.mpr hq)]
    exact Real.log_le_log (sub_pos.mpr hp) (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hl (r_nonneg _)) _)
  refine le_trans (gauss_error ?_ (obs_sub_law (mem_ball_zero_iff.mp hw.1) (pt_lt n u)) n) ?_
  · rw [K_depth hw.1,pt_diag]
    rw [pt_diag] at hh
    linarith [hw.2.2]
  · unfold totalRate
    push_cast
    rw [add_mul, one_mul]
    exact le_add_left le_rfl

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitWalkBallot -/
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
local instance bCountPalmOrbitWalkBallot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitWalkBallot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitWalkBallot : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitWalkBallot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def ceilingAt (m n : ℕ) : ℝ := slack n + m + 4 + 2 * tolerance n
def walkTest (u : B) (m n : ℕ) := {x : Ω |
  |walk u n n x| ≤ ceilingAt m n ∧ ∀ j ≤ n, walk u n j x ≤ ceilingAt m n}

theorem tolerance_nonneg (n : ℕ) : 0 ≤ tolerance n := mul_nonneg two_pos.le (slack_nonneg _)
theorem ceiling_nonneg (m n : ℕ) : 0 ≤ ceilingAt m n := by
  unfold ceilingAt
  have := slack_nonneg n
  have := tolerance_nonneg n
  positivity

theorem ballot_comparison (u : B) {w : ℂ} {n : ℕ} (hw : w ∈ shell n) (he : w = ray ‖w‖ u)
    (m : ℕ) :
    Pstd (ballot u w n m) ≤
      Pstd (walkTest u m n) + (totalRate n + (totalRate n + totalRate n)) := by
  let E := {x | tolerance n < |obs w x - obs (pt n u) x|}
  have h : ballot u w n m ⊆ walkTest u m n ∪
      (errorSet (angleError u) n ∪ (errorSet (radialError u n) n ∪ E)) := by
    intro x hx
    by_cases hb : x ∈ errorSet (angleError u) n ∪ (errorSet (radialError u n) n ∪ E)
    · exact Or.inr hb
    rw [mem_union,mem_union,not_or,not_or] at hb
    refine Or.inl ⟨?_,fun j hj => ?_⟩
    · have h₁ := abs_le.mp (outside_error hb.2.1 (le_refl n))
      have h₂ := abs_le.mp (show |obs w x - obs (pt n u) x| ≤ tolerance n from not_lt.mp hb.2.2)
      have h₃ := abs_le.mp hx.1
      unfold radialError at h₁
      unfold ceilingAt
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],
        by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    · have h₁ := abs_le.mp (outside_error hb.2.1 hj)
      have h₂ := abs_le.mp (outside_error hb.1 hj)
      unfold radialError at h₁
      unfold angleError at h₂
      unfold ceilingAt
      linarith [hx.2 j hj]
  exact (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add (angle_error u n)
      ((measure_union_le _ _).trans (add_le_add (radial_error u n) (last_error u hw he)))))))

theorem critical_of_walk (A : SmoothBasis) {p : ℝ} (hp : 0 < p)
    (hb : ∀ m : ℕ, ∃ a : ℕ → ℝ≥0∞, (∑' n, a n) ≠ ∞ ∧
      ∀ n u, Pstd (walkTest u m n) ≤ a n) :
    Embedded (localLaw A p 2) (imageHaar target) (change target) (chartOf target) := by
  refine critical_of_ballot A hp (fun m => ?_)
  obtain ⟨a,ha,he⟩ := hb m
  refine ⟨fun n => a n + (totalRate n + (totalRate n + totalRate n)),?_,?_⟩
  · have hs : (∑' n, totalRate n) ≠ ∞ := error_summable
    simp only [ENNReal.tsum_add,ENNReal.add_ne_top,and_self]
    exact ⟨ha,hs⟩
  intro n w hw u hu
  exact (ballot_comparison u hw hu m).trans (add_le_add_right (he n u) _)

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitSurvivalRate -/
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
local instance bCountPalmOrbitSurvivalRate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitSurvivalRate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitSurvivalRate : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitSurvivalRate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem modeSum_sub {s t : Finset ℕ} (h : s ⊆ t) (v : ℕ → ℝ) (x : Ω) :
    modeSum (t \ s) v x = modeSum t v x - modeSum s v x :=
  eq_sub_of_add_eq (Finset.sum_sdiff h)

def jump (S : ℕ → Finset ℕ) (v : ℕ → ℝ) (k i : ℕ) :=
  modeSum (S (min (i+1) k) \ S (min i k)) v

def survivalRate (n : ℕ) (a : ℝ) := smallRate n (a + 2*tolerance n) + totalRate n

theorem stays_estimate {S : ℕ → Finset ℕ} {v : ℕ → ℝ} {a : ℝ} {k n : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (hs : S 0 = ∅) (hm : Monotone S) (ha : 0 ≤ a)
    (hV : (n:ℝ)/4 ≤ energyOn (S k) v)
    (hΔ : ∀ i < k, energyOn (S (i+1) \ S i) v ≤ 26) :
    Pstd (stays S v k a) ≤ survivalRate n a := by
  have hJ : Pstd (errorSet (jump S v k) n) ≤ totalRate n := by
    refine errorSet_est (fun j _ => gauss_error ?_ (modeSum_law _ _) n)
    by_cases hj : j < k
    · rw [min_eq_left (Nat.succ_le_iff.mpr hj),min_eq_left hj.le]
      exact hΔ _ hj
    · simp [min_eq_right (not_lt.mp hj),min_eq_right (by omega : k ≤ j+1),energyOn]
  have he : ∀ x ∉ errorSet (jump S v k) n, ∀ i < k,
      modeSum (S (i+1)) v x - modeSum (S i) v x ≤ tolerance n := by
    intro x hx i hi
    have hh := (abs_le.mp (outside_error hx (hi.le.trans hk))).2
    rwa [jump,min_eq_left (Nat.succ_le_iff.mpr hi),min_eq_left hi.le,modeSum_sub
      (hm (Nat.le_succ _))] at hh
  refine (survival_compare hs hm ha (tolerance_nonneg n) he).trans (add_le_add ?_ hJ)
  have hd := tolerance_nonneg n
  simpa only [add_zero] using mode_interval hn hV (show 0 ≤ a + 2*tolerance n by positivity) 0

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitReverse -/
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
local instance bCountPalmOrbitReverse : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitReverse : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitReverse : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitReverse : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def backwards (n i : ℕ) := cutSet n n \ cutSet n (n-i)

theorem backwards_zero (n : ℕ) : backwards n 0 = ∅ := by simp [backwards]

theorem backwards_mono (n : ℕ) : Monotone (backwards n) :=
  fun _ _ h => Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
    (cut_increasing n (Nat.sub_le_sub_left h _))

theorem backwards_step (i n : ℕ) :
    backwards n (i+1) \ backwards n i = cutSet n (n-i) \ cutSet n (n-(i+1)) := by
  ext j
  have h₁ : j ∈ cutSet n (n-i) → j ∈ cutSet n n := fun hx =>
    cut_increasing n (Nat.sub_le _ _) hx
  simp only [backwards,Finset.mem_sdiff]
  tauto

theorem backwards_sum (u : B) (n i : ℕ) (x : Ω) :
    modeSum (backwards n i) (-terminal u n) x = walk u n (n-i) x - walk u n n x := by
  have he : modeSum (backwards n i) (-terminal u n) x =
      -modeSum (backwards n i) (terminal u n) x := by
    simp [modeSum,Finset.sum_neg_distrib]
  rw [he,backwards,modeSum_sub (cut_increasing _ (Nat.sub_le _ _)),neg_sub]
  rfl

theorem energy_neg (s : Finset ℕ) (v : ℕ → ℝ) : energyOn s (-v) = energyOn s v := by
  simp [energyOn]

theorem step_var (u : B) {i j n : ℕ} (h : i ≤ j) (hj : j ≤ n) (ht : j ≤ i+1) :
    energyOn (cutSet n j \ cutSet n i) (terminal u n) ≤ 26 := by
  have h' : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast ht
  linarith [(abs_le.mp (walk_increment u h hj)).2]

theorem segment_var (u : B) {i j n : ℕ} (hn : 100 ≤ n) (h : i+n/3 ≤ j) (hj : j ≤ n) :
    (n:ℝ)/4 ≤ energyOn (cutSet n j \ cutSet n i) (terminal u n) := by
  have h₁ : (100:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ)+3*i ≤ 3*j+2 := by exact_mod_cast (show n+3*i ≤ 3*j+2 by omega)
  linarith [(abs_le.mp (walk_increment u (by omega : i ≤ j) hj)).1]

theorem backwards_rate (u : B) {n : ℕ} (hn : 100 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Pstd (stays (backwards n) (-terminal u n) (n/3) a) ≤ survivalRate n a := by
  apply stays_estimate (by omega) (by omega) (backwards_zero n) (backwards_mono n) ha
  · rw [energy_neg]
    exact segment_var u hn (by omega : n-n/3+n/3 ≤ n) le_rfl
  · intro i hi
    rw [energy_neg,backwards_step i n]
    exact step_var u (by omega) (by omega) (by omega)

theorem forwards_rate (u : B) {n : ℕ} (hn : 100 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Pstd (stays (cutSet n) (terminal u n) (n/3) a) ≤ survivalRate n a := by
  apply stays_estimate (by omega) (by omega) (cut_zero n) (cut_increasing n) ha
  · have h := segment_var u hn (by omega : 0+n/3 ≤ n/3) (by omega)
    simpa only [cut_zero,Finset.sdiff_empty] using h
  · intro i hi
    exact step_var u (by omega) (by omega) le_rfl

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitBlocks -/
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
local instance bCountPalmOrbitBlocks : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitBlocks : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitBlocks : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitBlocks : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def blockSpace (s : Finset ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ (s : Set ℕ), LocalBoundary.coord i

theorem block_le (s : Finset ℕ) : blockSpace s ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup_le fun i => iSup_le fun _ => LocalBoundary.coord_le i

theorem block_indep {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (blockSpace s) (blockSpace t) Pstd :=
  indep_iSup_of_disjoint LocalBoundary.coord_le LocalBoundary.independent
    (Finset.disjoint_coe.mpr h)

theorem block_meas {s t : Finset ℕ} (h : s ⊆ t) (v : ℕ → ℝ) :
    Measurable[blockSpace t] (modeSum s v) := by
  letI : MeasurableSpace Ω := blockSpace t
  apply Finset.measurable_fun_sum
  intro i hi
  have hh : LocalBoundary.coord i ≤ blockSpace t :=
    le_iSup_of_le i (le_iSup_of_le (show i ∈ (t : Set ℕ) from h hi) le_rfl)
  have hm : Measurable (fun x : Ω => x i) := fun u hu => hh _ ⟨u,hu,rfl⟩
  exact hm.mul_const _

theorem stays_block {S : ℕ → Finset ℕ} (hm : Monotone S) (v : ℕ → ℝ) (k : ℕ) (a : ℝ)
    {s : Finset ℕ} (hs : S k ⊆ s) :
    MeasurableSet[blockSpace s] (stays S v k a) := by
  letI : MeasurableSpace Ω := blockSpace s
  simp only [stays,setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_le (block_meas ((hm (show i ≤ k from hi)).trans hs) v) measurable_const

theorem stays_independent {S T : ℕ → Finset ℕ} (hs : Monotone S) (ht : Monotone T)
    {k : ℕ} (hd : Disjoint (S k) (T k)) (v w : ℕ → ℝ) (a b : ℝ) :
    Pstd (stays S v k a ∩ stays T w k b) =
      Pstd (stays S v k a) * Pstd (stays T w k b) :=
  ((block_indep hd).indepSet_of_measurableSet
    (stays_block hs v k a (Finset.Subset.refl _))
    (stays_block ht w k b (Finset.Subset.refl _))).measure_inter_eq_mul

theorem independent_pair {s t : Finset ℕ} (h : Disjoint s t)
    {E : Set Ω} (he : MeasurableSet[blockSpace s] E) (v : ℕ → ℝ) :
    IndepFun (fun x => (E.indicator (fun _ => (1:ℝ)) x,modeSum s v x)) (modeSum t v) Pstd := by
  have hm : Measurable[blockSpace s] (fun x => (E.indicator (fun _ => (1:ℝ)) x,modeSum s v x)) :=
    (measurable_const.indicator he).prodMk (block_meas (Finset.Subset.refl _) v)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  exact ((block_indep h).indepSet_of_measurableSet (hm hu)
    (block_meas (Finset.Subset.refl _) v hv)).measure_inter_eq_mul

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitBridge -/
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
local instance bCountPalmOrbitBridge : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitBridge : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitBridge : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitBridge : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

theorem bridge_bound {s t : Finset ℕ} (h : Disjoint s t)
    {E : Set Ω} (he : MeasurableSet[blockSpace s] E) {v : ℕ → ℝ}
    {n : ℕ} (hn : 0 < n) (ht : (n:ℝ)/4 ≤ energyOn t v) {b : ℝ} (hb : 0 ≤ b) :
    Pstd (E ∩ {x | |modeSum t v x + modeSum s v x| ≤ b}) ≤ smallRate n b * Pstd E := by
  let F := fun x => (E.indicator (fun _ => (1:ℝ)) x, modeSum s v x)
  let G := modeSum t v
  let U := {y : ℝ × ℝ | y.1 = 1}
  let V := {p : (ℝ × ℝ) × ℝ | p.1 ∈ U ∧ |p.2 + p.1.2| ≤ b}
  have hu : MeasurableSet U := measurableSet_eq_fun measurable_fst measurable_const
  have hv : MeasurableSet V := (measurable_fst hu).inter
    (measurableSet_le (measurable_snd.add measurable_fst.snd).abs measurable_const)
  have hm : Measurable F := (measurable_const.indicator (block_le s _ he)).prodMk (modeSum_meas s v)
  have hg : Measurable G := modeSum_meas t v
  have hf : F ⁻¹' U = E := by
    ext x
    by_cases hx : x ∈ E <;> simp [F,U,hx]
  have hw : E ∩ {x | |modeSum t v x + modeSum s v x| ≤ b} =
      (fun x => (F x,G x)) ⁻¹' V := by
    ext x
    change (x ∈ E ∧ _) ↔ (x ∈ F ⁻¹' U ∧ _)
    rw [hf]
    rfl
  have hend := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hg.aemeasurable).mp
    (independent_pair h he v)
  rw [hw,← Measure.map_apply (hm.prodMk hg) hv,hend,Measure.prod_apply hv,
    ← hf,← Measure.map_apply hm hu,← setLIntegral_const,← lintegral_indicator hu]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    have heq : Prod.mk y ⁻¹' V = {z : ℝ | |z+y.2| ≤ b} := by
      ext z
      exact and_iff_right hy
    rw [heq]
    rw [show G = modeSum t v from rfl,modeSum_law]
    exact normal_interval hn ht hb y.2
  · rw [indicator_of_notMem hy,show Prod.mk y ⁻¹' V = ∅ by
      ext z
      simp [V,hy],measure_empty]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitThirds -/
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
local instance bCountPalmOrbitThirds : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitThirds : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitThirds : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitThirds : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

def middle (n : ℕ) := cutSet n (n-n/3) \ cutSet n (n/3)
def sides (n : ℕ) := cutSet n (n/3) ∪ backwards n (n/3)

theorem thirds_disjoint (n : ℕ) : Disjoint (cutSet n (n/3)) (backwards n (n/3)) := by
  refine Finset.disjoint_left.mpr fun i hi he => (Finset.mem_sdiff.mp he).2 ?_
  exact cut_increasing n (show n/3 ≤ n-n/3 by omega) hi

theorem middle_disjoint (n : ℕ) : Disjoint (sides n) (middle n) := by
  refine Finset.disjoint_left.mpr fun i hi he => ?_
  simp only [middle,Finset.mem_sdiff,sides,backwards,Finset.mem_union] at hi he
  tauto

theorem thirds_union (n : ℕ) : middle n ∪ sides n = cutSet n n := by
  unfold middle sides backwards
  rw [← Finset.union_assoc,Finset.sdiff_union_of_subset
    (cut_increasing n (show n/3 ≤ n-n/3 by omega)),
    Finset.union_sdiff_of_subset (cut_increasing n (Nat.sub_le n (n/3)))]

def endsStay (u : B) (n : ℕ) (a : ℝ) :=
  stays (cutSet n) (terminal u n) (n/3) a ∩
    stays (backwards n) (-terminal u n) (n/3) (2*a)

theorem ends_block (u : B) (n : ℕ) (a : ℝ) :
    MeasurableSet[blockSpace (sides n)] (endsStay u n a) :=
  (stays_block (cut_increasing n) _ _ _ Finset.subset_union_left).inter
    (stays_block (backwards_mono n) _ _ _ Finset.subset_union_right)

theorem ends_probability (u : B) {n : ℕ} (hn : 100 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Pstd (endsStay u n a) ≤ survivalRate n a * survivalRate n (2*a) := by
  rw [endsStay,stays_independent (cut_increasing n) (backwards_mono n) (thirds_disjoint n)]
  exact mul_le_mul (forwards_rate u hn ha) (backwards_rate u hn (by positivity)) (zero_le _) (zero_le _)

theorem walk_sides (u : B) (n m : ℕ) :
    walkTest u m n ⊆ endsStay u n (ceilingAt m n) ∩
      {x | |modeSum (middle n) (terminal u n) x + modeSum (sides n) (terminal u n) x| ≤
        ceilingAt m n} := by
  intro x hx
  refine ⟨⟨fun j hj => hx.2 j (by omega),fun j _ => ?_⟩,?_⟩
  · rw [backwards_sum]
    linarith [(abs_le.mp hx.1).1,hx.2 (n-j) (Nat.sub_le _ _)]
  · simp only [mem_setOf_eq,modeSum,← Finset.sum_union (middle_disjoint n).symm,thirds_union]
    exact hx.1

theorem three_factors (u : B) (m : ℕ) {n : ℕ} (hn : 100 ≤ n) :
    Pstd (walkTest u m n) ≤ smallRate n (ceilingAt m n) *
      (survivalRate n (ceilingAt m n) * survivalRate n (2 * ceilingAt m n)) := by
  have hv : (n:ℝ)/4 ≤ energyOn (middle n) (terminal u n) :=
    segment_var u hn (by omega : n/3+n/3 ≤ n-n/3) (Nat.sub_le _ _)
  exact (measure_mono (walk_sides u n m)).trans
    ((bridge_bound (middle_disjoint n) (ends_block u n _) (by omega) hv (ceiling_nonneg m n)).trans
      (mul_le_mul_of_nonneg_left (ends_probability u hn (ceiling_nonneg m n)) (zero_le _)))

end MarkLimit

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmOrbitDecay -/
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
local instance bCountPalmOrbitDecay : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmOrbitDecay : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmOrbitDecay : Nonempty B := ⟨unitMark⟩
local instance probPalmOrbitDecay : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

theorem totalRate_bound {n : ℕ} (hn : 0 < n) :
    totalRate n ≤ ENNReal.ofReal (2 * exp 13 / √(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := by positivity
  have h : (n:ℝ)+1 ≤ exp (slack n) := by
    rw [slack,two_mul,exp_add,exp_log (by positivity)]
    nlinarith
  have hs : √(n:ℝ) ≤ exp (slack n) :=
    le_trans (by nlinarith [sq_sqrt hp.le] : √(n:ℝ) ≤ (n:ℝ)+1) h
  unfold totalRate errorRate tolerance
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  apply (le_div_iff₀ (by positivity : 0 < √(n:ℝ))).mpr
  calc
    _ ≤ exp (slack n) * (exp (13 - 2*slack n) + exp (13 - 2*slack n)) * exp (slack n) := by
      gcongr
    _ = _ := by
      rw [← two_mul,← mul_assoc,mul_comm (exp (slack n)) 2,mul_assoc 2,
        ← exp_add,mul_assoc,← exp_add]
      ring_nf

theorem slack_eventually : ∀ᶠ n : ℕ in atTop, slack n ≤ 4 * (n:ℝ)^(1/12:ℝ) := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/12)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,eventually_ge_atTop 1] with n h hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : log (n:ℝ) ≤ (n:ℝ)^(1/12:ℝ) := by
    rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hp),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/12:ℝ))] at h
    exact h
  have hl := log_le_log (show 0 < (n:ℝ)+1 by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n)
  rw [log_mul (by norm_num) (by positivity)] at hl
  unfold slack
  linarith [Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/12),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def constantRate (m : ℕ) : ℝ := 160 + 4*m + 2*exp 13
def envelope (m n : ℕ) := ENNReal.ofReal (constantRate m * (n:ℝ)^(-5/12:ℝ))

theorem envelope_eq (m : ℕ) {n : ℕ} (hn : 0 < n) :
    envelope m n = ENNReal.ofReal (constantRate m * (n:ℝ)^(1/12:ℝ) / √(n:ℝ)) := by
  rw [envelope,show (-5/12:ℝ) = 1/12-1/2 by norm_num,Real.rpow_sub (by positivity),
    ← Real.sqrt_eq_rpow,mul_div_assoc]

end MarkLimit

end DiskDet.TripleAction.Palm

end
end
