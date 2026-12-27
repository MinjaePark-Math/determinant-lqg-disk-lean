import DiskDet.PalmJoinWall

/-! ## PalmJoinSeparate -/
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
local instance bCountPalmJoinSeparate : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinSeparate : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinSeparate : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinSeparate : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def halfRay (u : B) (r : Bool) : Ensemble Pstd Twig :=
  samples (fun i => if i.2 = r then pt (i.1+1) u else 0)
    (fun i => by by_cases h : i.2 = r <;> simp [h,pt_lt])

def separateRay (w z : B) : Ensemble ((Pstd).prod Pstd) Twig :=
  (halfRay w false).add (halfRay z true)

theorem separate_cov (w z : B) (i j : Twig) :
    (separateRay w z).cov i j = if i.2 = j.2 then (pairRay w z).cov i j else 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [separateRay,Ensemble.add,halfRay,pairRay,samples,K]

theorem separate_value (w z : B) {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional)
    (i : Twig) : (separateRay w z).val (x,y) i =
      if i.2 then pathAt z y (i.1+1) else pathAt w x (i.1+1) := by
  have hx' : obs 0 x = 0 := by rw [obs_eq hx (by simp),field_zero]
  have hy' : obs 0 y = 0 := by rw [obs_eq hy (by simp),field_zero]
  rcases i with ⟨i,_|_⟩ <;> simp [separateRay,Ensemble.add,halfRay,samples,hx',hy',pathAt]

theorem separate_lines (w z : B) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2)
    (hc : 0 ≤ b) (hd : b ≤ 2) (L : ℝ) :
    orthProb (separateRay w z) (pairWall w z a b) L ≤
    Pstd (pathAt w ⁻¹' down (line (max 0 (L+2)) (2-a))) *
    Pstd (pathAt z ⁻¹' down (line (max 0 (L+2)) (2-b))) := by
  rw [← Measure.prod_prod]
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae regular_ae,
    Measure.quasiMeasurePreserving_snd.ae regular_ae] with p hx hy
  intro h
  have he (i : Twig) := h i
  change ∀ i, (separateRay w z).val (p.1,p.2) i ≤ pairWall w z a b i + L at he
  simp_rw [separate_value w z hx hy] at he
  have h0 (u : B) (x : Ω) (hr : x ∉ exceptional) (s : ℝ) :
      pathAt u x 0 ≤ line (max 0 (L+2)) s 0 := by
    have hf : pt 0 u = 0 := by simp [pt,radiusAt]
    simp [pathAt,hf,obs_eq hr (by simp : ‖(0:ℂ)‖ < 1),field_zero,line]
  constructor
  · rintro (_|i)
    · exact h0 w _ hx _
    have ht := he (i,false)
    simp only [pairWall,Bool.false_eq_true,↓reduceIte] at ht
    unfold line
    nlinarith [mul_le_mul_of_nonneg_left (cross_floor w z (i+1)) hc,
      mul_le_mul_of_nonneg_left (root_lower (i+1) w) ha,le_max_right (0:ℝ) (L+2)]
  rintro (_|i)
  · exact h0 z _ hy _
  have ht := he (i,true)
  simp only [pairWall,↓reduceIte] at ht
  unfold line
  nlinarith [mul_le_mul_of_nonneg_left (cross_floor z w (i+1)) ha,
    mul_le_mul_of_nonneg_left (root_lower (i+1) z) hc,le_max_right (0:ℝ) (L+2)]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinScatter -/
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
local instance bCountPalmJoinScatter : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinScatter : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinScatter : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinScatter : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def weightedOrth (A : Ensemble P Twig) (w z : B) (a b L : ℝ) :=
  ((criticalScale a:ℝ≥0∞) * criticalScale b) * orthProb A (pairWall w z a b) L

theorem separate_bound : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (w z : B) {a b : ℝ},
    a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 → ∀ L,
    weightedOrth (separateRay w z) w z a b L ≤ C * ENNReal.ofReal (exp (8*max 0 (L+2))) := by
  obtain ⟨c,hc,h⟩ := ray_linear
  refine ⟨(ENNReal.ofReal (1/2) * ENNReal.ofReal (1/2)) * ENNReal.ofReal (c*c),by finiteness,?_⟩
  intro w z a b ha hb ha' hb' L
  have hs := sub_pos.mpr ha
  have ht := sub_pos.mpr hb
  have he := (separate_lines w z (by linarith : 0 ≤ a) ha.le (by linarith : 0 ≤ b) hb.le L).trans
    (mul_le_mul' (h w (le_max_left _ _) hs ha') (h z (le_max_left _ _) ht hb'))
  rw [← ENNReal.ofReal_mul (by positivity),mul_mul_mul_comm,mul_mul_mul_comm (2-a) c,
    ← exp_add,show 4*max 0 (L+2) + 4*max 0 (L+2) = 8*max 0 (L+2) by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hs.le] at he
  unfold weightedOrth
  refine (mul_le_mul_of_nonneg_left he (zero_le _)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_mul_mul_comm (criticalScale a:ℝ≥0∞) _ _ _,
    scale_cancel ha,scale_cancel hb]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

theorem transfer_cost (A : Ensemble P Twig) (Z : Ensemble Q Twig)
    {v : ℂ} (hv : ‖v‖ < 1) (h : crossOrder A Z (K v v))
    (w z : B) (a b t δ : ℝ) :
    weightedOrth A w z a b t * (bufferProb v δ)^2 ≤
      ∫⁻ x, weightedOrth Z w z a b (t+δ-obs v x) ∂Pstd := by
  have hf : (criticalScale a:ℝ≥0∞)*criticalScale b ≠ ∞ := by finiteness
  unfold weightedOrth
  rw [mul_assoc,lintegral_const_mul' _ _ hf]
  exact mul_le_mul_of_nonneg_left (buffer_bound A Z hv h _ t δ) (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinEnvelope -/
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
local instance bCountPalmJoinEnvelope : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinEnvelope : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinEnvelope : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinEnvelope : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem buffer_pos (v : ℂ) : ∃ q : ℕ, bufferProb v q ≠ 0 := by
  obtain ⟨q,hq⟩ := noise_band v
  exact ⟨q,ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero hq)
    (measure_mono fun x hx => (le_abs_self (obs v x)).trans hx))⟩

theorem max_cost (L q y : ℝ) (hq : 0 ≤ q) :
    ENNReal.ofReal (exp (8 * max 0 (L+q-y+2))) ≤
    ENNReal.ofReal (exp (8 * (q+2))) * ENNReal.ofReal (exp (8 * max 0 L)) *
      (1 + ENNReal.ofReal (exp (-8*y))) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,mul_add,mul_one,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  rcases le_total (L+q-y+2) 0 with h|h
  · rw [max_eq_left h]
    apply le_add_right
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [le_max_left (0:ℝ) L]))
  rw [max_eq_right h]
  apply le_add_left
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [le_max_right (0:ℝ) L]))

theorem upper_envelope {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (A : Ensemble P Twig) (w z : B),
    crossOrder A (separateRay w z) (K v v) → ∀ {a b : ℝ},
    a < 2 → b < 2 → 2-a ≤ 1/64 → 2-b ≤ 1/64 → ∀ L,
    weightedOrth A w z a b L ≤ C * ENNReal.ofReal (exp (8 * max 0 L)) := by
  obtain ⟨q,hq⟩ := buffer_pos v
  obtain ⟨c,hc,h⟩ := separate_bound
  let B₀ := ENNReal.ofReal (exp (8 * ((q:ℝ)+2)))
  let G := 1 + ENNReal.ofReal (exp ((-8)^2*K v v/2))
  have hb₀ : B₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hg : G ≠ ∞ := by unfold G;finiteness
  have hq' := pow_ne_zero 2 hq
  refine ⟨(c*B₀)*G/(bufferProb v q)^2, ENNReal.div_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hb₀) hg) hq',?_⟩
  intro A w z ho a b ha hb ha' hb' L
  rw [div_eq_mul_inv,mul_right_comm _ (_⁻¹),← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl hq')
    (Or.inl (show (bufferProb v q)^2 ≠ ∞ by unfold bufferProb;finiteness))]
  refine (transfer_cost A _ hv ho w z a b L q).trans ?_
  refine le_trans (lintegral_mono (μ := Pstd) fun x => (h w z ha hb ha' hb' _).trans
    (mul_le_mul_of_nonneg_left (max_cost L q (obs v x) (Nat.cast_nonneg _)) (zero_le c))) ?_
  have he : (∫⁻ x, 1 + ENNReal.ofReal (exp (-8*obs v x)) ∂Pstd) = G := by
    rw [lintegral_add_left measurable_const,exp_mean hv,lintegral_const,measure_univ,mul_one]
  rw [lintegral_const_mul' _ _ hc,lintegral_const_mul' _ _ (by finiteness),he]
  unfold B₀
  exact le_of_eq (by ac_rfl)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinLoss -/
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
local instance bCountPalmJoinLoss : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinLoss : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinLoss : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinLoss : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def smallCharges (a b : ℝ) := a < 2 ∧ b < 2 ∧ 2-a ≤ 1/64 ∧ 2-b ≤ 1/64

def envelopeAt (A : Ensemble P Twig) (w z : B) (C : ℝ≥0∞) :=
  ∀ {a b : ℝ}, smallCharges a b → ∀ L,
    weightedOrth A w z a b L ≤ C * ENNReal.ofReal (exp (8 * max 0 L))

omit [IsProbabilityMeasure P] in
theorem weighted_mono (A : Ensemble P Twig) (w z : B) (a b : ℝ) :
    Monotone (weightedOrth A w z a b) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (orth_mono A _ h) (zero_le _)

theorem weighted_fin (A : Ensemble P Twig) (w z : B) (a b L : ℝ) :
    weightedOrth A w z a b L ≠ ∞ := by unfold weightedOrth orthProb;finiteness

omit [IsProbabilityMeasure P] in
theorem weighted_point (A : Ensemble P Twig) (w z : B) {C : ℝ≥0∞} (h : envelopeAt A w z C)
    {a b : ℝ} (hc : smallCharges a b) (L δ k y : ℝ) (hd : 0 ≤ δ) (hk : 0 ≤ k) :
    weightedOrth A w z a b (L+δ-y) ≤ weightedOrth A w z a b (L+2*δ) +
      (C * ENNReal.ofReal (exp (8*max 0 (L+δ)-k*δ))) * ENNReal.ofReal (exp ((-8-k)*y)) := by
  rcases le_total (-δ) y with hy|hy
  · exact le_add_right (weighted_mono A w z a b (by linarith))
  refine le_add_left ((h hc _).trans ?_)
  rw [mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have he : max 0 (L+δ-y) ≤ max 0 (L+δ) - y :=
    max_le (by linarith [le_max_left (0:ℝ) (L+δ)]) (by linarith [le_max_right (0:ℝ) (L+δ)])
  linarith [mul_le_mul_of_nonneg_left hy hk]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

theorem buffered_loss (A : Ensemble P Twig) (Z : Ensemble Q Twig) {v : ℂ} (hv : ‖v‖ < 1)
    (ho : crossOrder A Z (K v v)) (w z : B) {C : ℝ≥0∞} (hf : C ≠ ∞)
    (h : envelopeAt Z w z C) {a b : ℝ} (hc : smallCharges a b) (L : ℝ)
    {δ k : ℝ} (hd : 0 ≤ δ) (hk : 0 ≤ k) :
    weightedOrth A w z a b L * (bufferProb v δ)^2 ≤ weightedOrth Z w z a b (L+2*δ) +
      C * ENNReal.ofReal (exp (8*max 0 (L+δ)-k*δ+(-8-k)^2*K v v/2)) := by
  refine (transfer_cost A Z hv ho w z a b L δ).trans ?_
  refine (lintegral_mono (μ := Pstd) fun x => weighted_point Z w z h hc L δ k (obs v x) hd hk).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top),
    exp_mean hv,mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinMiss -/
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
local instance bCountPalmJoinMiss : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinMiss : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinMiss : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinMiss : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem missing_buffer {v : ℂ} (hv : ‖v‖ < 1) {k : ℝ} (hk : 0 ≤ k) (δ : ℝ) :
    1 ≤ bufferProb v δ + ENNReal.ofReal (exp (-k*δ+k^2*K v v/2)) := by
  let E := {x | obs v x ≤ δ}
  have he : MeasurableSet E := measurableSet_le (obs_meas _) measurable_const
  have ht : Pstd E + Pstd Eᶜ = 1 := by rw [measure_add_measure_compl he,measure_univ]
  refine ht.ge.trans (add_le_add le_rfl ?_)
  rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le,← exp_mean hv,← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top,← lintegral_indicator_one he.compl]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ Eᶜ
  · rw [indicator_of_mem hx,Pi.one_apply,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    apply ENNReal.one_le_ofReal.mpr
    apply one_le_exp_iff.mpr
    have hh : δ < obs v x := lt_of_not_ge hx
    nlinarith
  rw [indicator_of_notMem hx]
  exact zero_le _

theorem buffer_error {v : ℂ} (hv : ‖v‖ < 1) {δ : ℝ} (hd : 0 < δ) (hK : K v v ≤ δ^4) :
    1 ≤ (bufferProb v δ)^2 + 2 * ENNReal.ofReal (exp (1-δ⁻¹)) := by
  let p := bufferProb v δ
  let e := ENNReal.ofReal (exp (1-δ⁻¹))
  have h : 1 ≤ p + e := by
    refine (missing_buffer hv (by positivity : 0 ≤ (δ^2)⁻¹) δ).trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
    refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))) ?_
    field_simp
    nlinarith
  have hp : p ≤ 1 := prob_le_one
  have he : p ≤ p^2 + e := by
    have hh := mul_le_mul_of_nonneg_left h (zero_le p)
    rw [mul_one,mul_add,← sq] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_of_le_one_left (zero_le e) hp))
  rw [two_mul,← add_assoc]
  exact h.trans (add_le_add he le_rfl)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinError -/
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
local instance bCountPalmJoinError : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinError : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinError : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinError : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def costAt (C : ℝ≥0∞) (L : ℝ) := C * ENNReal.ofReal (exp (8*max 0 (L+13)+41))

def lossAt (C : ℝ≥0∞) (L δ : ℝ) :=
  costAt C L * ENNReal.ofReal (exp (-δ⁻¹)) +
    (C * ENNReal.ofReal (exp (8 * max 0 (L+13)))) * (2 * ENNReal.ofReal (exp (1-δ⁻¹)))

theorem exponent_bound {δ V : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hv : V ≤ δ^4)
    {r L : ℝ} (hr : r ≤ L) :
    8*max 0 (r+δ)-(δ^2)⁻¹*δ+(-8-(δ^2)⁻¹)^2*V/2 ≤
      8*max 0 (L+13)+41 + -δ⁻¹ := by
  have he : (-8-(δ^2)⁻¹)^2*V ≤ 81 := by
    refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    rw [show (-8-(δ^2)⁻¹)^2*δ^4 = (8*δ^2+1)^2 by field_simp;ring]
    nlinarith [show 8*δ^2+1 ≤ 9 by nlinarith]
  rw [show (δ^2)⁻¹*δ = δ⁻¹ by field_simp]
  linarith [max_le_max (le_refl (0:ℝ)) (show r+δ ≤ L+13 by linarith)]

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

theorem shift_transfer (A : Ensemble P Twig) (Z : Ensemble Q Twig) {v : ℂ} (hv : ‖v‖ < 1)
    (ho : crossOrder A Z (K v v)) (w z : B) {C : ℝ≥0∞} (hf : C ≠ ∞)
    (hA : envelopeAt A w z C) (hZ : envelopeAt Z w z C)
    {a b : ℝ} (hc : smallCharges a b) {L r : ℝ} (hr : r ≤ L)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (hK : K v v ≤ δ^4) :
    weightedOrth A w z a b r ≤ weightedOrth Z w z a b (r+2*δ) + lossAt C L δ := by
  have he := buffered_loss A Z hv ho w z hf hZ hc r hd.le (by positivity : 0 ≤ (δ^2)⁻¹)
  have h := mul_le_mul_of_nonneg_left (buffer_error hv hd hK) (zero_le (weightedOrth A w z a b r))
  rw [mul_one,mul_add] at h
  rw [lossAt,← add_assoc]
  refine h.trans (add_le_add (he.trans (add_le_add le_rfl ?_))
    (mul_le_mul_of_nonneg_right ((hA hc r).trans ?_) (zero_le _)))
  · rw [costAt,mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (exponent_bound hd hu hK hr))) (zero_le _)
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by norm_num)))) (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinDistance -/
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
local instance bCountPalmJoinDistance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinDistance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinDistance : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinDistance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def edgeAt (C : ℝ≥0∞) (L δ : ℝ) :=
  ENNReal.ofReal (2*δ/anchor * exp 12) * (C * ENNReal.ofReal (exp (8*max 0 (L+12))))

theorem pair_shift (w z : B) {C : ℝ≥0∞} (h : envelopeAt (pairRay w z) w z C)
    {a b : ℝ} (hc : smallCharges a b) {L r : ℝ} (hr : r ≤ L)
    {δ : ℝ} (hd : 0 < δ) (hu : 2*δ ≤ anchor) :
    weightedOrth (pairRay w z) w z a b (r+2*δ) ≤
      weightedOrth (pairRay w z) w z a b r + edgeAt C L δ := by
  have hp := anchor_pos
  have he := pair_step w z a b (by positivity : 0 ≤ 2*δ/anchor) ((div_le_one hp).mpr hu) r
  rw [div_mul_cancel₀ _ hp.ne'] at he
  unfold weightedOrth
  refine (mul_le_mul_of_nonneg_left he (zero_le _)).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal _)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact (h hc (r+12)).trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (by linarith)) (by norm_num)))) (zero_le _))

theorem pair_distance (A : Ensemble P Twig) (w z : B) {C : ℝ≥0∞} (hf : C ≠ ∞)
    (hA : envelopeAt A w z C) (hZ : envelopeAt (pairRay w z) w z C)
    {v : ℂ} (hv : ‖v‖ < 1) (ho : crossOrder A (pairRay w z) (K v v))
    (ho' : crossOrder (pairRay w z) A (K v v))
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (ht : 2*δ ≤ anchor) (hK : K v v ≤ δ^4)
    {a b : ℝ} (hc : smallCharges a b) (L : ℝ) :
    dist (weightedOrth A w z a b L).toReal (weightedOrth (pairRay w z) w z a b L).toReal ≤
      (edgeAt C L δ + lossAt C L δ).toReal := by
  have h₁ := shift_transfer A _ hv ho w z hf hA hZ hc (le_refl L) hd hu hK
  have h₂ := shift_transfer _ A hv ho' w z hf hZ hA hc
    (by linarith : L-2*δ ≤ L) hd hu hK
  rw [sub_add_cancel] at h₂
  have h₃ := pair_shift w z hZ hc (le_refl L) hd ht
  have h₄ := pair_shift w z hZ hc (by linarith : L-2*δ ≤ L) hd ht
  rw [sub_add_cancel] at h₄
  have hm : edgeAt C L δ + lossAt C L δ ≠ ∞ := by
    unfold edgeAt lossAt costAt
    finiteness
  have hj := h₁.trans (add_le_add h₃ le_rfl)
  rw [add_assoc] at hj
  have hk := h₄.trans (add_le_add h₂ le_rfl)
  rw [add_assoc,add_comm (lossAt _ _ _)] at hk
  have hs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨weighted_fin _ _ _ _ _ _,hm⟩) hj
  have hs' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨weighted_fin _ _ _ _ _ _,hm⟩) hk
  rw [ENNReal.toReal_add (weighted_fin _ _ _ _ _ _) hm] at hs hs'
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinVanish -/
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
local instance bCountPalmJoinVanish : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinVanish : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinVanish : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinVanish : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem distance_zero {C : ℝ≥0∞} (hf : C ≠ ∞) (L : ℝ) :
    Tendsto (fun δ : ℝ => (edgeAt C L δ + lossAt C L δ).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun δ : ℝ => exp (-δ⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have hj : Tendsto (fun δ : ℝ => ENNReal.ofReal (exp (-δ⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hi
  have hk : Tendsto (fun δ : ℝ => 2*ENNReal.ofReal (exp (1-δ⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hj
      (Or.inr (by finiteness : (2:ℝ≥0∞)*ENNReal.ofReal (exp 1) ≠ ∞))
    simpa only [sub_eq_add_neg,exp_add,ENNReal.ofReal_mul (exp_pos _).le,mul_assoc,mul_zero] using h
  have h₀ : Tendsto (fun δ : ℝ => ENNReal.ofReal (2*δ/anchor * exp 12)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => 2*δ/anchor * exp 12) := by fun_prop
    simpa using ENNReal.tendsto_ofReal ((h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have h₁ : Tendsto (edgeAt C L) (𝓝[>] 0) (𝓝 0) := by
    simpa only [edgeAt,zero_mul] using ENNReal.Tendsto.mul_const h₀
      (Or.inr (by finiteness : C*ENNReal.ofReal (exp (8*max 0 (L+12))) ≠ ∞))
  have h₂ := ENNReal.Tendsto.const_mul hj
    (Or.inr (by unfold costAt;finiteness : costAt C L ≠ ∞))
  have h₃ := ENNReal.Tendsto.const_mul hk
    (Or.inr (by finiteness : C*ENNReal.ofReal (exp (8*max 0 (L+13))) ≠ ∞))
  have ht : Tendsto (fun δ => edgeAt C L δ + lossAt C L δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [lossAt,mul_zero,add_zero] using h₁.add (h₂.add h₃)
  simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinControl -/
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
local instance bCountPalmJoinControl : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinControl : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinControl : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinControl : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem envelope_mono {A : Ensemble P Twig} {w z : B} {C D : ℝ≥0∞}
    (hc : envelopeAt A w z C) (hd : C ≤ D) : envelopeAt A w z D := by
  intro a b h L
  exact (hc h L).trans (mul_le_mul_of_nonneg_right hd (zero_le _))

def pairedLaw := (Pstd).prod Pstd
instance paired_prob : IsProbabilityMeasure pairedLaw := by unfold pairedLaw;infer_instance

theorem pair_ceiling {w z : B} (hne : w ≠ z) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ ∀ i j : Twig, i.2 ≠ j.2 →
      (pairRay w z).cov i j + 1 ≤ K u u := by
  have hd : 0 < ‖z.val - w.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm)))
  obtain ⟨N,hN⟩ := exists_nat_ge (-log ‖z.val-w.val‖)
  have hs : exp (-(N:ℝ)-1) ≤ ‖z.val-w.val‖ := (le_log_iff_exp_le hd).mp (by linarith)
  have he (i j : ℕ) : K (pt i w) (pt j z) + 1 ≤
      K (pt (N+3) baseRay) (pt (N+3) baseRay) := by
    have h := cross_upper N hne hs i j
    rw [pt_diag] at h ⊢
    push_cast at h ⊢
    linarith
  refine ⟨pt (N+3) baseRay,pt_lt _ _,?_⟩
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> try exact (h rfl).elim
  · exact he (i+1) (j+1)
  change K (pt (i+1) z) (pt (j+1) w) + 1 ≤ _
  rw [kernel_symm]
  exact he _ _

theorem common_ceiling {w z : B} (hne : w ≠ z) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ envelopeAt (pairRay w z) w z C ∧
      ∀ (A : Ensemble pairedLaw Twig), crossOrder A (pairRay w z) 1 → envelopeAt A w z C := by
  obtain ⟨u,hu,hh⟩ := pair_ceiling hne
  obtain ⟨c,hc,h⟩ := upper_envelope (P := Pstd) hu
  obtain ⟨d,hd,k⟩ := upper_envelope (P := pairedLaw) hu
  refine ⟨c+d,ENNReal.add_ne_top.mpr ⟨hc,hd⟩,?_,?_⟩
  · refine envelope_mono ?_ (le_add_right (le_refl c))
    have he : crossOrder (pairRay w z) (separateRay w z) (K u u) := by
      constructor
      · intro i j he
        rw [separate_cov,if_pos he]
      intro i j he
      rw [separate_cov,if_neg he,zero_add]
      linarith [hh i j he]
    exact fun _ _ ha => h _ _ _ he ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  intro A hA
  refine envelope_mono ?_ (le_add_left (le_refl d))
  have he : crossOrder A (separateRay w z) (K u u) := by
    constructor
    · intro i j he
      rw [separate_cov,if_pos he,hA.1 i j he]
    intro i j he
    rw [separate_cov,if_neg he,zero_add]
    exact (hA.2 i j he).trans (hh i j he)
  exact fun _ _ ha => k _ _ _ he ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinApprox -/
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
local instance bCountPalmJoinApprox : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinApprox : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinApprox : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinApprox : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def orthSeq (A : Ensemble P Twig) (w z : B) (a : ℕ → ℝ) (L : ℝ) (q : ℕ × ℕ) :=
  (weightedOrth A w z (a q.1) (a q.2) L).toReal

def approximablePair (w z : B) (a : ℕ → ℝ) (L : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ (v : ℂ) (A : Ensemble pairedLaw Twig),
    ‖v‖ < 1 ∧ K v v ≤ δ^4 ∧ crossOrder A (pairRay w z) (K v v) ∧
    crossOrder (pairRay w z) A (K v v) ∧ CauchySeq (orthSeq A w z a L)

theorem charges_eventually {a : ℕ → ℝ} (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2)) :
    ∀ᶠ q : ℕ × ℕ in atTop, smallCharges (a q.1) (a q.2) := by
  have he : ∀ᶠ i in atTop, 2-a i ≤ 1/64 := by
    filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (2:ℝ)-1/64 < 2))] with i hi
    linarith
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually he] with q h₁ h₂
  exact ⟨hb _,hb _,h₁,h₂⟩

theorem pair_cauchy {w z : B} (hne : w ≠ z) {a : ℕ → ℝ}
    (hb : ∀ i, a i < 2) (ht : Tendsto a atTop (𝓝 2)) {L : ℝ} (h : approximablePair w z a L) :
    CauchySeq (orthSeq (pairRay w z) w z a L) := by
  obtain ⟨C,hC,hZ,hA⟩ := common_ceiling hne
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hsmall := (distance_zero hC L).eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/3))
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 ∧ 2*δ ≤ anchor := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
      (eventually_le_nhds (half_pos anchor_pos)).filter_mono nhdsWithin_le_nhds] with δ hd hu hk
    exact ⟨hd,hu,by linarith⟩
  obtain ⟨δ,⟨hd,hu,hk⟩,he⟩ := (hδ.and hsmall).exists
  obtain ⟨v,A,hv,hK,ho,ho',hs⟩ := h δ hd
  have hg : crossOrder A (pairRay w z) 1 := by
    refine ⟨ho.1,fun i j hij => (ho.2 i j hij).trans (add_le_add le_rfl ?_)⟩
    exact hK.trans (pow_le_one₀ hd.le hu)
  let X := orthSeq (pairRay w z) w z a L
  let Y := orthSeq A w z a L
  have hxy : ∀ᶠ q in atTop, dist (Y q) (X q) < ε/3 := by
    filter_upwards [charges_eventually hb ht] with q hq
    exact lt_of_le_of_lt (pair_distance A w z hC (hA A hg) hZ hv ho ho' hd hu hk hK hq L) he
  obtain ⟨j,hj⟩ := eventually_atTop.mp hxy
  obtain ⟨k,hk'⟩ := Metric.cauchySeq_iff.mp hs (ε/3) (by positivity)
  refine ⟨j ⊔ k,fun p hp q hq => ?_⟩
  have hu' := hj p (le_sup_left.trans hp)
  have hv' := hj q (le_sup_left.trans hq)
  rw [dist_comm] at hu'
  refine (dist_triangle4 (X p) (Y p) (Y q) (X q)).trans_lt ?_
  have ht' : dist (Y p) (Y q) < ε/3 := hk' p (le_sup_right.trans hp) q (le_sup_right.trans hq)
  linarith

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinOff -/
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
local instance bCountPalmJoinOff : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinOff : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinOff : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinOff : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem normalized_orth (m : ℕ) (w z : B) (a b : ℝ) :
    normalizedPair m a b (w,z) = weightedOrth (pairRay w z) w z a b m * factor (√(a*b)) w z := by
  rw [weightedOrth,pair_prob w z a b (Nat.cast_nonneg _),normalizedPair,crossDensity]
  ac_rfl

theorem off_approx (m : ℕ) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2))
    (h : ∀ᵐ p ∂mCircle.prod mCircle, p.1 ≠ p.2 → approximablePair p.1 p.2 a m) :
    offLimit m a := by
  let f := fun p : B × B => orthSeq (pairRay p.1 p.2) p.1 p.2 a m
  refine ⟨fun p => ENNReal.ofReal (limUnder atTop (f p)) * factor (√(2*2)) p.1 p.2,?_⟩
  filter_upwards [h] with p hp
  intro hne
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (pair_cauchy hne hb ht (hp hne))
  have ht' : Tendsto (f p) atTop (𝓝 v) := hv
  rw [ht'.limUnder_eq]
  have he : Tendsto (fun q : ℕ × ℕ => factor (√(a q.1 * a q.2)) p.1 p.2)
      atTop (𝓝 (factor (√(2*2)) p.1 p.2)) := by
    have hc : Continuous (fun r => factor r p.1 p.2) := by
      unfold factor kernel
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    rw [← prod_atTop_atTop_eq]
    exact (hc.tendsto _).comp ((ht.comp tendsto_fst).mul (ht.comp tendsto_snd)).sqrt
  refine (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal ht') (Or.inr ENNReal.ofReal_ne_top)
    he (Or.inr ENNReal.ofReal_ne_top)).congr' (Eventually.of_forall ?_)
  intro q
  refine Eq.trans ?_ (normalized_orth m p.1 p.2 (a q.1) (a q.2)).symm
  exact congrArg (· * factor (√(a q.1*a q.2)) p.1 p.2)
    (ENNReal.ofReal_toReal (weighted_fin _ _ _ _ _ _))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinAbel -/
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
local instance bCountPalmJoinAbel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinAbel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinAbel : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinAbel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

def abelTerm (x : ℂ) (n : ℕ) := x^(n+1) * ((↑((n:ℝ)+1) : ℂ)⁻¹)

theorem abel_decay {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖abelTerm x (n+1) - x * abelTerm x n‖ ≤
    ((n:ℝ)+1)⁻¹ - (↑(n+1:ℕ)+1:ℝ)⁻¹ := by
  have he : abelTerm x (n+1) - x * abelTerm x n =
      x^(n+1+1) * (↑((↑(n+1:ℕ)+1:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹) : ℂ) := by
    unfold abelTerm
    rw [Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_inv,mul_sub]
    rw [pow_succ x (n+1)]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (inv_anti₀
      (by positivity : 0 < (n:ℝ)+1) (by push_cast;linarith)))]
  exact (mul_le_of_le_one_left (by
    have h : (↑(n+1:ℕ)+1:ℝ)⁻¹ ≤ ((n:ℝ)+1)⁻¹ :=
      inv_anti₀ (by positivity) (by push_cast;linarith)
    linarith) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)).trans (by linarith)

theorem abel_term_bound {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖abelTerm x n‖ ≤ ((n:ℝ)+1)⁻¹ := by
  rw [abelTerm,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

def abelPartial (x : ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, abelTerm x j

theorem abel_tail {x : ℂ} (hx : ‖x‖ ≤ 1) (m n : ℕ) (hm : n ≤ m) :
    ‖(1-x)*(abelPartial x m - abelPartial x n) - abelTerm x n‖ ≤ ((n:ℝ)+1)⁻¹ := by
  induction hm using Nat.decreasingInduction with
  | self => simpa using abel_term_bound hx m
  | of_succ n _ ih =>
    have he : abelPartial x (n+1) = abelPartial x n + abelTerm x n :=
      Finset.sum_range_succ _ _
    rw [show (1-x)*(abelPartial x m - abelPartial x n) - abelTerm x n =
      ((1-x)*(abelPartial x m - abelPartial x (n+1)) - abelTerm x (n+1)) +
      (abelTerm x (n+1) - x*abelTerm x n) by rw [he];ring]
    exact (norm_add_le _ _).trans (by linarith [abel_decay hx n])

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmJoinLogTail -/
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
local instance bCountPalmJoinLogTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmJoinLogTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmJoinLogTail : Nonempty B := ⟨unitMark⟩
local instance probPalmJoinLogTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem abel_log {x : ℂ} (hx : ‖x‖ < 1) (n : ℕ) :
    ‖1-x‖ * ‖-Complex.log (1-x) - abelPartial x n‖ ≤ 2 * ((n:ℝ)+1)⁻¹ := by
  have hs : HasSum (abelTerm x) (-Complex.log (1-x)) := by
    have he := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hx)
    unfold abelTerm
    simpa [div_eq_mul_inv] using he
  have ht : Tendsto (abelPartial x) atTop (𝓝 (-Complex.log (1-x))) := hs.tendsto_sum_nat
  have hh := (((ht.sub_const (abelPartial x n)).const_mul (1-x)).sub_const (abelTerm x n)).norm
  have hu : ‖(1-x)*(-Complex.log (1-x)-abelPartial x n)-abelTerm x n‖ ≤ ((n:ℝ)+1)⁻¹ :=
    le_of_tendsto hh ((eventually_ge_atTop n).mono (fun m hm => abel_tail hx.le m n hm))
  rw [← norm_mul,two_mul]
  exact (norm_le_norm_sub_add _ (abelTerm x n)).trans (add_le_add hu (abel_term_bound hx.le n))

def partialK (n : ℕ) (z w : ℂ) :=
  ∑ j ∈ Finset.range (2*n), mode j z * mode j w

theorem two_modes (z w : ℂ) (k : ℕ) :
    mode (2*k) z * mode (2*k) w + mode (2*k+1) z * mode (2*k+1) w =
      2 * (abelTerm (z * conj w) k).re := by
  simp only [mode, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
    show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, if_true,
    one_ne_zero, if_false]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  rw [mul_mul_mul_comm (Real.sqrt _), ← sq, Real.sq_sqrt (by positivity)]
  rw [abelTerm,← div_eq_mul_inv,show (↑((k:ℝ)+1):ℂ) = ↑(k+1:ℕ) by push_cast;rfl,
    Complex.div_natCast_re,mul_pow,← map_pow,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem partial_eq (n : ℕ) (z w : ℂ) : partialK n z w = 2*(abelPartial (z*conj w) n).re := by
  induction n with
  | zero => simp [partialK,abelPartial]
  | succ n ih =>
    unfold partialK abelPartial at *
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih,Finset.sum_range_succ,Complex.add_re,mul_add,add_assoc,two_modes]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
