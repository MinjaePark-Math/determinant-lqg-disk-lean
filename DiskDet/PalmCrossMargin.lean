import DiskDet.PalmCrossGap

/-! ## PalmCrossCauchy -/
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
local instance bCountPalmCrossCauchy : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCauchy : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCauchy : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCauchy : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

include ha hb in
theorem gram_from_away (m : ℕ) (ht : Tendsto a atTop (𝓝 2))
    (ho : offLimit m a) (hn : thinGram a m) : gramLimit a m := by
  apply (hilbert_criterion ha hb m ht).mpr
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε^2/4
  have hp : 0 < δ := by unfold δ;positivity
  obtain ⟨N,hN⟩ := hn _ (ENNReal.ofReal_pos.mpr hp)
  obtain ⟨L,hL⟩ := away_limit hb m N ht ho
  rw [← prod_atTop_atTop_eq] at hL
  have hh := (((hL.comp (tendsto_fst.prodMk tendsto_fst)).sub hL).sub
    (hL.comp (tendsto_snd.prodMk tendsto_fst))).add (hL.comp (tendsto_snd.prodMk tendsto_snd))
  have hq := hh.eventually (gt_mem_nhds (show L-L-L+L < δ by linarith))
  have he : ∀ᶠ i in atTop, 3 ≤ a i + a i := (ht.add ht).eventually (le_mem_nhds (by norm_num))
  rw [prod_atTop_atTop_eq] at hq
  obtain ⟨⟨j,k⟩,hj⟩ := eventually_atTop.mp hq
  obtain ⟨l,hl⟩ := eventually_atTop.mp (he.and hN)
  refine ⟨j+k+l,?_⟩
  intro r hr s hs
  obtain ⟨hr₁,hr₂⟩ := hl r (by omega)
  obtain ⟨hs₁,hs₂⟩ := hl s (by omega)
  have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr₂
  have hs' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs₂
  rw [ENNReal.toReal_ofReal hp.le] at hr' hs'
  have hb' := hj (r,s) (show j ≤ r ∧ k ≤ s by constructor <;> omega)
  simp only [Function.comp_def] at hb'
  have hg := wall_error m N (ha r) (hb r) (ha s) (hb s) hr₁ hs₁
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  dsimp only [δ] at *
  linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossCovariance -/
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
local instance bCountPalmCrossCovariance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossCovariance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossCovariance : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossCovariance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

def diffCov (U V : J → J → ℝ) (t : ℝ) (k j : J) :=
  sin t * cos t * (V k j - U k j)

def move (n : ℕ) (U V : J → J → ℝ) (t : ℝ) (x y : J → ℝ) (j : J) :=
  mix t x y j - (n:ℝ)^2/2 * (sin t)^2 * (V j j - U j j)

def velocityAt (n : ℕ) (U V : J → J → ℝ) (t : ℝ) (x y : J → ℝ) (j : J) :=
  speed t x y j - (n:ℝ)^2 * diffCov U V t j j

def noiseVar (U V : J → J → ℝ) (t : ℝ) (j : J) :=
  sin t ^ 2 * U j j + cos t ^ 2 * V j j

theorem turn_tilt (hx : Measurable X) (hy : Measurable Y)
    (hu : tilts P X X U U) (hv : tilts P Y Y V V)
    (j : J) (n : ℕ) (t s : ℝ) {H : (J → ℝ) → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ p, HalfPlane.tilt s (noiseVar U V t j) (speed t (X p.1) (Y p.2) j) *
      H (move n U V t (X p.1) (Y p.2)) ∂P.prod P) =
    ∫⁻ p, H (fun k => move n U V t (X p.1) (Y p.2) k + s * diffCov U V t k j) ∂P.prod P := by
  let F := fun q : (J → ℝ) × (J → ℝ) × (J → ℝ) => H (move n U V t q.1 q.2.2)
  have hf : Measurable F := hh.comp (by unfold move mix;fun_prop)
  have he (x y : J → ℝ) : HalfPlane.tilt s (noiseVar U V t j) (speed t x y j) =
      HalfPlane.tilt (s*(-sin t)) (U j j) (x j) * HalfPlane.tilt (s*cos t) (V j j) (y j) := by
    unfold HalfPlane.tilt noiseVar speed
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  simp_rw [he]
  refine (double_tilt hy hv hx hx hu j (s*(-sin t)) (s*cos t) hf).trans ?_
  refine lintegral_congr fun p => ?_
  unfold F
  congr 1
  funext k
  unfold move mix diffCov
  ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossDiscount -/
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
local instance bCountPalmCrossDiscount : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossDiscount : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossDiscount : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossDiscount : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

theorem charge_shift (D : Finset J) (n : ℕ) (b y v : J → ℝ) (j : J)
    (s : ℝ) (hs : 0 ≤ s) (hv : ∀ k, 0 ≤ v k) :
    exp (-s*((n:ℝ)^2*v j)) * weightAt D n b (fun k => y k + s*v k) j ≤
    weightAt D n b y j := by
  have he : smooth D n b (fun k => y k + s*v k) ≤ smooth D n b y := by
    unfold smooth
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply Finset.sum_le_sum
    intro k _
    unfold charge
    apply exp_le_exp.mpr
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub (le_add_of_nonneg_right (mul_nonneg hs (hv k))) le_rfl) (sq_nonneg _)) le_rfl
  unfold weightAt
  rw [← mul_assoc,mul_left_comm (exp _) ((n:ℝ)^2)]
  have h : exp (-s*((n:ℝ)^2*v j)) * charge n b (fun k => y k + s*v k) j = charge n b y j := by
    unfold charge
    rw [← exp_add]
    congr 1
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left he (by unfold charge;positivity)

theorem turn_inequality (hx : Measurable X) (hy : Measurable Y)
    (hu : tilts P X X U U) (hv : tilts P Y Y V V) (h : ∀ k j, U k j ≤ V k j)
    (D : Finset J) (n : ℕ) (b : J → ℝ) {t : ℝ} (hs : 0 ≤ sin t) (hc : 0 ≤ cos t)
    (j : J) (s : ℝ) (hp : 0 < s) :
    (∫⁻ p, HalfPlane.tilt s (noiseVar U V t j) (velocityAt n U V t (X p.1) (Y p.2) j) *
      ENNReal.ofReal (weightAt D n b (move n U V t (X p.1) (Y p.2)) j) ∂P.prod P) ≤
    ∫⁻ p, ENNReal.ofReal (weightAt D n b (move n U V t (X p.1) (Y p.2)) j) ∂P.prod P := by
  let c := exp (-s*((n:ℝ)^2*diffCov U V t j j))
  let H := fun y => ENNReal.ofReal (c * weightAt D n b y j)
  have hh : Measurable H := by unfold H weightAt smooth charge; fun_prop
  refine le_trans ?_ ((turn_tilt hx hy hu hv j n t s hh).le.trans ?_)
  · apply lintegral_mono
    intro p
    dsimp only [H,HalfPlane.tilt,velocityAt]
    rw [ENNReal.ofReal_mul (show 0 ≤ c by unfold c;positivity),← mul_assoc,
      ← ENNReal.ofReal_mul (exp_pos (s * speed t (X p.1) (Y p.2) j - s^2 * noiseVar U V t j / 2)).le]
    unfold c
    rw [← exp_add]
    exact le_of_eq (by congr 3;ring)
  apply lintegral_mono
  intro p
  exact ENNReal.ofReal_le_ofReal (charge_shift D n b _ (fun k => diffCov U V t k j) j s hp.le
    (fun k => mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (h k j))))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTurn -/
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
local instance bCountPalmCrossTurn : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTurn : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTurn : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTurn : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem diff_move (n : ℕ) (U V : J → J → ℝ) (x y : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun r => move n U V r x y j) (velocityAt n U V t x y j) t := by
  convert (diff_mix x y t j).sub ((((Real.hasDerivAt_sin t).pow 2).const_mul ((n:ℝ)^2/2)).mul_const
    (V j j - U j j)) using 1
  unfold velocityAt diffCov
  ring

theorem diff_turn (n : ℕ) (U V : J → J → ℝ) (D : Finset J) (b x y : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => smooth D n b (move n U V r x y))
      (∑ j ∈ D, -(velocityAt n U V t x y j * weightAt D n b (move n U V t x y) j)) t := by
  have h (j : J) (_ : j ∈ D) :
      HasDerivAt (fun r => charge n b (move n U V r x y) j)
        (charge n b (move n U V t x y) j * ((n:ℝ)^2 * velocityAt n U V t x y j)) t :=
    ((((diff_move n U V x y t j).sub_const (b j)).const_mul ((n:ℝ)^2)).sub_const (n:ℝ)).exp
  convert (HasDerivAt.fun_sum h).neg.exp using 1
  rw [mul_neg,Finset.mul_sum,Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [weightAt,smooth,Pi.neg_apply]
  ring
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

def turnCost (X Y : S → J → ℝ) (U V : J → J → ℝ) (n : ℕ) (j : J) (p : S × S) :=
  (|X p.1 j| + |Y p.2 j| + (n:ℝ)^2*|V j j - U j j|)*(n:ℝ)^2

def turnFlux (X Y : S → J → ℝ) (U V : J → J → ℝ) (D : Finset J)
    (n : ℕ) (b : J → ℝ) (t : ℝ) (j : J) (p : S × S) :=
  velocityAt n U V t (X p.1) (Y p.2) j * weightAt D n b (move n U V t (X p.1) (Y p.2)) j

omit [MeasurableSpace S] in
theorem turn_bound (X Y : S → J → ℝ) (U V : J → J → ℝ) {D : Finset J}
    (n : ℕ) (b : J → ℝ) (t : ℝ) {j : J} (hj : j ∈ D) (p : S × S) :
    ‖turnFlux X Y U V D n b t j p‖ ≤ turnCost X Y U V n j p := by
  have hh := weight_mem hj n b (move n U V t (X p.1) (Y p.2))
  rw [turnFlux,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh.1]
  unfold turnCost
  refine mul_le_mul ?_ hh.2 hh.1 (by positivity)
  unfold velocityAt
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add (speed_le _ _ _ _) ?_)
  rw [abs_neg]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),diffCov,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (abs_sin_le_one t) (abs_nonneg _)
    (abs_cos_le_one t))

theorem turn_integrable (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ j, Integrable (fun x => X x j) P) (hk : ∀ j, Integrable (fun x => Y x j) P)
    (U V : J → J → ℝ) {D : Finset J} (n : ℕ) (b : J → ℝ) (t : ℝ)
    {j : J} (hj : j ∈ D) : Integrable (turnFlux X Y U V D n b t j) (P.prod P) := by
  have hc : Integrable (turnCost X Y U V n j) (P.prod P) :=
    ((((hi j).abs.comp_fst P).add ((hk j).abs.comp_snd P)).add (integrable_const _)).mul_const _
  refine hc.mono' ?_ (ae_of_all _ (turn_bound X Y U V n b t hj))
  unfold turnFlux velocityAt speed weightAt smooth charge move mix
  exact Measurable.aestronglyMeasurable (by fun_prop)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTurnSign -/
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
local instance bCountPalmCrossTurnSign : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTurnSign : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTurnSign : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTurnSign : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

theorem turn_sign (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ j, Integrable (fun x => X x j) P) (hk : ∀ j, Integrable (fun x => Y x j) P)
    (hu : tilts P X X U U) (hv : tilts P Y Y V V) (h : ∀ k j, U k j ≤ V k j)
    {D : Finset J} (n : ℕ) (b : J → ℝ) {t : ℝ} (hs : 0 ≤ sin t) (hc : 0 ≤ cos t)
    {j : J} (hj : j ∈ D) : (∫ p, turnFlux X Y U V D n b t j p ∂P.prod P) ≤ 0 := by
  let H := fun p : S × S => weightAt D n b (move n U V t (X p.1) (Y p.2)) j
  have hh : Integrable H (P.prod P) := by
    refine (integrable_const ((n:ℝ)^2)).mono' ?_ ?_
    · unfold H weightAt smooth charge move mix
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with p
    have hh := weight_mem hj n b (move n U V t (X p.1) (Y p.2))
    exact (Real.norm_of_nonneg hh.1).le.trans hh.2
  exact sign_of_tilt (noiseVar U V t j) (fun p : S × S => (weight_mem hj n b (move n U V t (X p.1) (Y p.2))).1) hh
    (W := fun p : S × S => velocityAt n U V t (X p.1) (Y p.2) j)
    (by unfold velocityAt speed;fun_prop) (turn_integrable hx hy hi hk U V n b t hj)
    (turn_inequality hx hy hu hv h D n b hs hc j)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTurnDerivative -/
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
local instance bCountPalmCrossTurnDerivative : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTurnDerivative : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTurnDerivative : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTurnDerivative : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

def turnTest (X Y : S → J → ℝ) (U V : J → J → ℝ) (D : Finset J)
    (n : ℕ) (b : J → ℝ) (t : ℝ) (p : S × S) :=
  smooth D n b (move n U V t (X p.1) (Y p.2))

theorem turn_derivative (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ j, Integrable (fun x => X x j) P) (hk : ∀ j, Integrable (fun x => Y x j) P)
    (U V : J → J → ℝ) (D : Finset J) (n : ℕ) (b : J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ∫ p, turnTest X Y U V D n b r p ∂P.prod P)
      (∑ j ∈ D, -(∫ p, turnFlux X Y U V D n b t j p ∂P.prod P)) t := by
  have hm (r : ℝ) : Integrable (turnTest X Y U V D n b r) (P.prod P) := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · unfold turnTest smooth charge move mix
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with p
    have h := smooth_mem D n b (move n U V r (X p.1) (Y p.2))
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  have he : Integrable (fun p => ∑ j ∈ D, turnCost X Y U V n j p) (P.prod P) :=
    integrable_finset_sum D fun j _ =>
      ((((hi j).abs.comp_fst P).add ((hk j).abs.comp_snd P)).add (integrable_const _)).mul_const _
  have hf (j) (hj : j ∈ D) : Integrable (fun p => -turnFlux X Y U V D n b t j p) (P.prod P) :=
    (turn_integrable hx hy hi hk U V n b t hj).neg
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := turnTest X Y U V D n b) (x₀ := t)
    (F' := fun r p => ∑ j ∈ D, -turnFlux X Y U V D n b r j p)
    one_pos (Eventually.of_forall fun r => (hm r).1) (hm t) (integrable_finset_sum D hf).1
    (ae_of_all _ fun p r _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j hj => (norm_neg _).le.trans (turn_bound X Y U V n b r hj p)))
    he (ae_of_all _ fun p r _ => diff_turn n U V D b (X p.1) (Y p.2) r)).2
  rw [integral_finset_sum D hf] at hd
  simpa only [integral_neg] using hd

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLaplace -/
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
local instance bCountPalmCrossLaplace : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLaplace : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLaplace : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLaplace : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
variable {X Y : S → J → ℝ} {U V : J → J → ℝ}

theorem laplace_comparison (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ j, Integrable (fun x => X x j) P) (hk : ∀ j, Integrable (fun x => Y x j) P)
    (hu : tilts P X X U U) (hv : tilts P Y Y V V) (h : ∀ k j, U k j ≤ V k j)
    (D : Finset J) (n : ℕ) (b : J → ℝ) :
    (∫ x, smooth D n b (X x) ∂P) ≤
    ∫ y, smooth D n b (fun j => Y y j - (n:ℝ)^2/2 * (V j j - U j j)) ∂P := by
  let f := fun t => ∫ p, turnTest X Y U V D n b t p ∂P.prod P
  have hd : Differentiable ℝ f :=
    fun t => (turn_derivative hx hy hi hk U V D n b t).differentiableAt
  have hf : MonotoneOn f (Icc 0 (π/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn ?_
    intro t h'
    obtain ⟨ht₁,ht₂⟩ := interior_subset h'
    have hs := sin_nonneg_of_nonneg_of_le_pi ht₁ (by linarith [pi_pos])
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) ht₂
    rw [show deriv f t = _ from (turn_derivative hx hy hi hk U V D n b t).deriv]
    exact Finset.sum_nonneg fun j hj => neg_nonneg.mpr (turn_sign hx hy hi hk hu hv h n b hs hc hj)
  have he : f 0 ≤ f (π/2) := hf ⟨le_rfl,by positivity⟩ ⟨by positivity,le_rfl⟩ (by positivity)
  have h₀ (p : S × S) : turnTest X Y U V D n b 0 p = smooth D n b (X p.1) := by
    unfold turnTest
    congr 1
    funext j
    simp [move,mix]
  have h₁ (p : S × S) : turnTest X Y U V D n b (π/2) p =
      smooth D n b (fun j => Y p.2 j - (n:ℝ)^2/2 * (V j j - U j j)) := by
    unfold turnTest
    congr 1
    funext j
    simp [move,mix]
  unfold f at he
  simp_rw [h₀,h₁] at he
  rw [integral_fun_fst (fun x => smooth D n b (X x)),integral_fun_snd
    (fun y => smooth D n b (fun j => Y y j - (n:ℝ)^2/2 * (V j j - U j j)))] at he
  simpa using he

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossEnsemble -/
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
local instance bCountPalmCrossEnsemble : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossEnsemble : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossEnsemble : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossEnsemble : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

structure Ensemble (P : Measure S) (J : Type*) where
  val : S → J → ℝ
  cov : J → J → ℝ
  meas : Measurable val
  integ : ∀ j, Integrable (fun x => val x j) P
  tilt : tilts P val val cov cov

def samples (z : J → ℂ) (hz : ∀ j, ‖z j‖ < 1) : Ensemble Pstd J where
  val := fun x j => obs (z j) x
  cov := fun i j => K (z i) (z j)
  meas := measurable_pi_lambda _ fun _ => obs_meas _
  integ := fun j => obs_integrable (hz j)
  tilt := obs_tilts z z hz hz

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

def Ensemble.add (A : Ensemble P J) (B' : Ensemble Q J) : Ensemble (P.prod Q) J where
  val := fun p j => A.val p.1 j + B'.val p.2 j
  cov := fun k j => A.cov k j + B'.cov k j
  meas := by have hx := A.meas; have hy := B'.meas; fun_prop
  integ := fun j => ((A.integ j).comp_fst Q).add ((B'.integ j).comp_snd P)
  tilt := by
    intro j s H hh
    have hx := A.meas
    have hy := B'.meas
    let F := fun p : (J → ℝ) × (J → ℝ) =>
      ∫⁻ y, H ((fun i => p.1 i + (B'.val y i + s*B'.cov i j)),
        fun i => p.2 i + (B'.val y i + s*B'.cov i j)) ∂Q
    have hf : Measurable F := Measurable.lintegral_prod_right (hh.comp (by fun_prop))
    have he (x y : ℝ) : HalfPlane.tilt s (A.cov j j+B'.cov j j) (x+y) =
        HalfPlane.tilt s (A.cov j j) x * HalfPlane.tilt s (B'.cov j j) y := by
      unfold HalfPlane.tilt
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [lintegral_prod _ (by unfold HalfPlane.tilt;fun_prop),
      lintegral_prod _ (by exact (hh.comp (by fun_prop)).aemeasurable)]
    refine Eq.trans ?_ ((A.tilt j s F hf).trans ?_)
    · refine lintegral_congr fun x => ?_
      simp only [mul_assoc]
      rw [lintegral_const_mul' _ _ (show HalfPlane.tilt s (A.cov j j) (A.val x j) ≠ ∞ from
        ENNReal.ofReal_ne_top)]
      exact congrArg (_ * ·) (B'.tilt j s (fun p =>
        H ((fun i => A.val x i + p.1 i),fun i => A.val x i + p.2 i)) (hh.comp (by fun_prop)))
    · refine lintegral_congr fun x => lintegral_congr fun y => ?_
      dsimp
      congr 2 <;> funext i <;> ring

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossLift -/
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
local instance bCountPalmCrossLift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossLift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossLift : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossLift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

def Ensemble.left (A : Ensemble P J) (Q : Measure T) [IsProbabilityMeasure Q] :
    Ensemble (P.prod Q) J where
  val := fun p => A.val p.1
  cov := A.cov
  meas := A.meas.comp measurable_fst
  integ := fun j => (A.integ j).comp_fst Q
  tilt := by
    intro j s H hh
    have hx := A.meas
    rw [lintegral_prod _ (by unfold HalfPlane.tilt;fun_prop),
      lintegral_prod _ (by exact (hh.comp (by fun_prop)).aemeasurable)]
    simp only [lintegral_const,measure_univ,mul_one]
    exact A.tilt j s H hh

def Ensemble.right (A : Ensemble Q J) (P : Measure S) [IsProbabilityMeasure P] :
    Ensemble (P.prod Q) J where
  val := fun p => A.val p.2
  cov := A.cov
  meas := A.meas.comp measurable_snd
  integ := fun j => (A.integ j).comp_snd P
  tilt := by
    intro j s H hh
    have hx := A.meas
    rw [lintegral_prod _ (by unfold HalfPlane.tilt;fun_prop),
      lintegral_prod _ (by exact (hh.comp (by fun_prop)).aemeasurable)]
    simp only [lintegral_const,measure_univ,mul_one]
    exact A.tilt j s H hh

theorem ensemble_compare (A : Ensemble P J) (Z : Ensemble Q J) (c : ℝ)
    (h : ∀ k j, A.cov k j ≤ Z.cov k j)
    (he : ∀ j, Z.cov j j - A.cov j j = c)
    (D : Finset J) (n : ℕ) (b : J → ℝ) :
    (∫ x, smooth D n b (A.val x) ∂P) ≤
    ∫ y, smooth D n b (fun j => Z.val y j - (n:ℝ)^2/2*c) ∂Q := by
  let X := A.left Q
  let Y := Z.right P
  have hh := laplace_comparison X.meas Y.meas X.integ Y.integ X.tilt Y.tilt h D n b
  change (∫ p, smooth D n b (A.val p.1) ∂P.prod Q) ≤
    (∫ p, smooth D n b (fun j => Z.val p.2 j - (n:ℝ)^2/2 * (Z.cov j j-A.cov j j)) ∂P.prod Q) at hh
  simp_rw [he] at hh
  rw [integral_fun_fst (fun x => smooth D n b (A.val x)),integral_fun_snd
    (fun y => smooth D n b (fun j => Z.val y j - (n:ℝ)^2/2*c))] at hh
  simpa using hh

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossBranch -/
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
local instance bCountPalmCrossBranch : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossBranch : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossBranch : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossBranch : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

abbrev Twig := ℕ × Bool

def raySample (t : Twig → ℕ) : Ensemble Pstd Twig :=
  samples (fun i => pt (t i) baseRay) (fun _ => pt_lt _ _)

def twoSample (w z : B) : Ensemble Pstd Twig :=
  samples (fun i => pt i.1 (if i.2 then z else w)) (fun _ => pt_lt _ _)

def leftTime (n : ℕ) (i : Twig) := if i.2 then 0 else i.1 - n
def rightTime (n : ℕ) (i : Twig) := if i.2 then i.1 - n else 0
def trunkTime (n : ℕ) (i : Twig) := min i.1 n

def treeLaw := ((Pstd).prod Pstd).prod ((Pstd).prod Pstd)
instance treeProb : IsProbabilityMeasure treeLaw := by unfold treeLaw;infer_instance

def tree (n : ℕ) : Ensemble treeLaw Twig :=
  ((raySample (trunkTime n)).add (raySample (fun _ => 2))).add
    ((raySample (leftTime n)).add (raySample (rightTime n)))

theorem raySample_lower (t : Twig → ℕ) (i j : Twig) :
    2*(min (t i) (t j):ℕ) ≤ (raySample t).cov i j := by
  change 2*↑(min (t i) (t j)) ≤ K (pt (t i) baseRay) (pt (t j) baseRay)
  rcases le_total (t i) (t j) with h|h
  · rw [min_eq_left h]
    exact ray_cov _ h
  rw [min_eq_right h,kernel_symm]
  exact ray_cov _ h

theorem tree_diag (n : ℕ) (w z : B) (j : Twig) :
    (tree n).cov j j - (twoSample w z).cov j j = 4 := by
  have h : trunkTime n j + leftTime n j + rightTime n j = j.1 := by
    unfold trunkTime leftTime rightTime
    split <;> omega
  have he := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at he
  simp only [tree,twoSample,Ensemble.add,raySample,samples,pt_diag]
  push_cast
  linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossTree -/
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
local instance bCountPalmCrossTree : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossTree : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossTree : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossTree : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def shared (n : ℕ) (i j : Twig) :=
  if i.2 = j.2 then min i.1 j.1 else min (min i.1 j.1) n

theorem tree_lower (n : ℕ) (i j : Twig) :
    2*(shared n i j:ℝ)+4 ≤ (tree n).cov i j := by
  have h :
      min (trunkTime n i) (trunkTime n j) + min (leftTime n i) (leftTime n j) +
        min (rightTime n i) (rightTime n j) = shared n i j := by
    unfold shared trunkTime leftTime rightTime
    cases hi : i.2 <;> cases hj : j.2 <;> simp <;> omega
  rw [← h]
  push_cast
  change _ ≤ ((raySample (trunkTime n)).cov i j + K (pt 2 baseRay) (pt 2 baseRay)) +
    ((raySample (leftTime n)).cov i j + (raySample (rightTime n)).cov i j)
  rw [pt_diag]
  have h₁ := raySample_lower (trunkTime n) i j
  have h₂ := raySample_lower (leftTime n) i j
  have h₃ := raySample_lower (rightTime n) i j
  push_cast at h₁ h₂ h₃ ⊢
  linarith

theorem tree_order (n : ℕ) {w z : B} (hs : exp (-(n:ℝ)-1) ≤ ‖z.val-w.val‖) (i j : Twig) :
    (twoSample w z).cov i j ≤ (tree n).cov i j := by
  have ht : (twoSample w z).cov i j ≤ 2*(↑(min i.1 j.1):ℝ)+4 := by
    simp only [twoSample,samples]
    rcases le_total i.1 j.1 with h|h
    · rw [min_eq_left h,kernel_symm]
      exact K_le_time _ _ _ _
    rw [min_eq_right h]
    exact K_le_time _ _ _ _
  refine le_trans ?_ (tree_lower n i j)
  unfold shared
  split
  · exact ht
  next h =>
    rcases le_total (min i.1 j.1) n with h'|h'
    · rw [min_eq_left h']
      exact ht
    rw [min_eq_right h']
    have hne : w ≠ z := by
      intro he
      rw [he,sub_self,norm_zero] at hs
      exact (exp_pos _).not_ge hs
    have hu (k l : ℕ) := cross_upper n hne hs k l
    simp only [pt_diag,Nat.cast_add,Nat.cast_ofNat] at hu
    simp only [twoSample,samples]
    cases hi : i.2 <;> cases hj : j.2 <;> simp [hi,hj] at h ⊢
    · linarith [hu i.1 j.1]
    rw [kernel_symm]
    linarith [hu j.1 i.1]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossFork -/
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
local instance bCountPalmCrossFork : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossFork : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossFork : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossFork : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem ray_min {n : ℕ} {w z : B} (h : ‖z.val-w.val‖ ≤ exp (-(n:ℝ))) (i : ℕ) :
    2*(↑(min i n):ℝ)-4 ≤ K (pt i w) (ray 1 z) := by
  rw [K,pt,ray,chord,mul_one]
  have hu := norm_sub_le_norm_sub_add_norm_sub z.val w.val ((radiusAt i:ℂ)*w.val)
  rw [← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,w.property,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (r_lt i))] at hu
  have hl := norm_sub_norm_le z.val ((radiusAt i:ℂ)*w.val)
  rw [z.property,radial_norm (r_nonneg _)] at hl
  have h₁ : exp (-(n:ℝ)) ≤ exp (-↑(min i n)) :=
    exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (min_le_right _ _)))
  have h₂ : exp (-(i:ℝ)) ≤ exp (-↑(min i n)) :=
    exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr (min_le_left _ _)))
  have he : 1 - radiusAt i ≤ exp (-(i:ℝ)) := by
    nlinarith [r_time i,r_nonneg i,r_lt i]
  have hh := log_le_log (lt_of_lt_of_le (sub_pos.mpr (r_lt i)) hl)
    (show ‖z.val - (radiusAt i:ℂ)*w.val‖ ≤ 2*exp (-↑(min i n)) by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hh
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

def forkWall (n : ℕ) (a b L : ℝ) (i : Twig) :=
  L + 4 + (2 - if i.2 then b else a)*i.1 - (if i.2 then a else b)*trunkTime n i

theorem fork_pass {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2) (hc : 0 ≤ b) (hd : b ≤ 2)
    {n : ℕ} {w z : B} (h : ‖z.val-w.val‖ ≤ exp (-(n:ℝ))) {L : ℝ} {x : Ω}
    (hx : x ∈ crossEvent a b L L w z) (i : Twig) :
    (twoSample w z).val x i ≤ forkWall n a b L i := by
  rcases i with ⟨j,_|_⟩
  · have he := hx.1 j
    unfold crossPath at he
    change pathAt w x j ≤ L + 4 + (2-a)*j - b*↑(min j n)
    nlinarith [mul_le_mul_of_nonneg_left (ray_min h j) hc,
      mul_le_mul_of_nonneg_left (root_lower j w) ha]
  have h' : ‖w.val-z.val‖ ≤ exp (-(n:ℝ)) := (norm_sub_rev _ _).le.trans h
  have he := hx.2 j
  unfold crossPath at he
  change pathAt z x j ≤ L + 4 + (2-b)*j - a*↑(min j n)
  nlinarith [mul_le_mul_of_nonneg_left (ray_min h' j) ha,
    mul_le_mul_of_nonneg_left (root_lower j z) hc]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCrossMargin -/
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
local instance bCountPalmCrossMargin : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCrossMargin : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCrossMargin : Nonempty B := ⟨unitMark⟩
local instance probPalmCrossMargin : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def stages (M : ℕ) : Finset Twig := (Finset.range M) ×ˢ Finset.univ

def margin (k : ℕ) (b : Twig → ℝ) (i : Twig) := b i + slack i.1 / (k:ℝ)^2

def penalty := 2 * ∑' i, exp (-slack i)

theorem pass_lower (M : ℕ) {k : ℕ} (hk : 0 < k) {b y : Twig → ℝ}
    (h : ∀ i, y i ≤ b i) : exp (-penalty) ≤ smooth (stages M) k (margin k b) y := by
  apply exp_le_exp.mpr
  apply neg_le_neg
  have hh (i : Twig) : charge k (margin k b) y i ≤ exp (-slack i.1) := by
    unfold charge margin
    apply exp_le_exp.mpr
    have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (k:ℝ)) (sub_nonpos.mpr (h i))
    have he : (k:ℝ)^2 * (slack i.1/(k:ℝ)^2) = slack i.1 := by field_simp
    rw [← sub_sub,mul_sub,he]
    linarith
  refine (Finset.sum_le_sum (s := stages M) (fun i _ => hh i)).trans ?_
  rw [stages,Finset.sum_product,penalty]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (slack_sum.sum_le_tsum _ (fun _ _ => (exp_pos _).le)) two_pos.le

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
