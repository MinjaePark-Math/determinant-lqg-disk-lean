import DiskDet.PalmTrioLink

/-! ## PalmTrioRead -/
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
local instance bCountPalmTrioRead : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioRead : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioRead : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioRead : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def decodedGrid (m : ℕ) :=
  {y : Ω | ∀ j : ℕ, ∀ i : Fin (gridSize j),
    readPath y (gridPt j i) j ≤ 2*(j:ℝ) + slack j + m}

theorem decoded_meas (m : ℕ) : MeasurableSet (decodedGrid m) := by
  simp only [decodedGrid,setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply j).comp
      (readPath_meas.comp (measurable_id.prodMk (measurable_const (a := gridPt j i))))) measurable_const

theorem decoded_iff (m : ℕ) {x : Ω} (hx : x ∉ exceptional) :
    observe x ∈ decodedGrid m ↔ x ∈ goodGrid m := by
  simp only [decodedGrid,mem_setOf_eq,readPath_sample hx]
  rfl

def threeRead (a : ℝ) (w z u : B) (x : Ω) :=
  inserted a w (inserted a z (inserted a u (observe x)))

theorem decoded_three {x : Ω} (hx : x ∉ exceptional) (a : ℝ) (w z u v : B) (j : ℕ) :
    readPath (threeRead a w z u x) v j =
      obs (pt j v) x + a/2*K (pt j v) (ray 1 u) +
        a/2*K (pt j v) (ray 1 z) + a/2*K (pt j v) (ray 1 w) := by
  refine readPath_eq _ _ _ (f := fun v => obs (pt j v) x +
    a/2*K (pt j v) (ray 1 u) + a/2*K (pt j v) (ray 1 z) + a/2*K (pt j v) (ray 1 w))
    ((((DiskDet.TripleAction.rays.cont_obs hx j).add (continuous_const.mul (cont_K j u))).add
      (continuous_const.mul (cont_K j z))).add (continuous_const.mul (cont_K j w))) ?_
  intro k
  simp only [threeRead,inserted,addRoot,observe,rays,allRays,Nat.unpair_pair]

theorem decoded_bands {x : Ω} (hx : x ∉ exceptional) {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {w z u : B} {m : ℕ} (h : threeRead a w z u x ∈ decodedGrid m) :
    x ∈ gridBand (2-a) (m+4) w ∩ gridBand (2-a) (m+4) z ∩ gridBand (2-a) (m+4) u := by
  have he (v : B) (j : ℕ) := h j ⟨gridIndex j v,grid_lt _ _⟩
  simp only [decoded_three hx] at he
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals
    intro j
    unfold nearProbe gridRead gridLine
  · linarith [he w j,mul_le_mul_of_nonneg_left (grid_lower j w) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j w)) z j) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j w)) u j) ha.le]
  · linarith [he z j,mul_le_mul_of_nonneg_left (grid_lower j z) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j z)) w j) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j z)) u j) ha.le]
  · linarith [he u j,mul_le_mul_of_nonneg_left (grid_lower j u) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j u)) z j) ha.le,
      mul_le_mul_of_nonneg_left (cross_floor (gridPt j (gridIndex j u)) w j) ha.le]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioDensity -/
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
local instance bCountPalmTrioDensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioDensity : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioDensity : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioDensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def spread (n : ℕ) := {p : B × B × B | apart n p.1 p.2.1 ∧ apart n p.1 p.2.2 ∧ apart n p.2.1 p.2.2}

theorem spread_meas (n : ℕ) : MeasurableSet (spread n) := by
  simp only [spread,apart,setOf_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le measurable_const (by fun_prop)))

def pairCap (n : ℕ) := ENNReal.ofReal (exp (2*((n:ℝ)+1)))

theorem apart_price {n : ℕ} {w z : B} (h : apart n w z) {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    factor a w z ≤ pairCap n := by
  have hh : exp (-(n:ℝ)-1) < ‖z.val-w.val‖ :=
    (exp_lt_exp.mpr (sub_lt_self _ one_pos)).trans_le h
  have ht := factor_bound ha.le ha.le hh
  rw [Real.sqrt_mul_self ha.le] at ht
  exact ht.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (show a*a/2 ≤ 2 by nlinarith) (by positivity))))

theorem three_density (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℕ) {a : ℝ}, 0 < a → a < 2 → 2-a ≤ 1/128 →
      ∀ (w z u : B), (w,z,u) ∈ spread n →
      interaction a w z u * Pstd (threeRead a w z u ⁻¹' decodedGrid m) ≤
        C * ENNReal.ofReal (2-a)^3 * ENNReal.ofReal (exp (3/64*(m+4))) := by
  obtain ⟨C,hC,h⟩ := grid_triple (pt_lt (n+10+2) baseRay)
  refine ⟨(pairCap n*pairCap n*pairCap n)*C,by unfold pairCap;finiteness,?_⟩
  intro m a ha hb hd w z u hs
  obtain ⟨hw,hz,hu⟩ := hs
  have hi := mul_le_mul' (mul_le_mul' (apart_price hw ha hb) (apart_price hz ha hb)) (apart_price hu ha hb)
  have ht := h w z u (apart_link hw) (apart_link hz) (apart_link hu) (sub_pos.mpr hb) hd
    (m+4) (by positivity)
  have hh : Pstd (threeRead a w z u ⁻¹' decodedGrid m) ≤ _ := (measure_mono_ae
    (regular_ae.mono fun _ hx hy => decoded_bands hx ha hb hy)).trans ht
  exact (mul_le_mul' hi hh).trans_eq (by ac_rfl)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioRoot -/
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
local instance bCountPalmTrioRoot : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioRoot : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioRoot : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioRoot : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def separatedCube (n : ℕ) (μ : Measure B) :=
  ∫⁻ w, ∫⁻ z, ∫⁻ u, (spread n).indicator (1 : B × B × B → ℝ≥0∞) (w,z,u) ∂μ ∂μ ∂μ

def gridTest (n m : ℕ) (p : B × B × B × R) :=
  (spread n).indicator (1 : B × B × B → ℝ≥0∞) (p.1,p.2.1,p.2.2.1) *
  (decodedGrid m).indicator (1 : Ω → ℝ≥0∞) p.2.2.2.1

theorem gridTest_meas (n m : ℕ) : Measurable (gridTest n m) :=
  ((measurable_one.indicator (spread_meas n)).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).mul
    ((measurable_one.indicator (decoded_meas m)).comp measurable_snd.snd.snd.fst)

theorem threeRead_meas (a : ℝ) (w z u : B) : Measurable (threeRead a w z u) :=
  (inserted_meas a w).comp ((inserted_meas a z).comp ((inserted_meas a u).comp observe_meas))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem separated_root (n m : ℕ) :
    (∫⁻ x in goodGrid m, separatedCube n (sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ w, ∫⁻ z, ∫⁻ u, (spread n).indicator (fun p =>
        interaction a p.1 p.2.1 p.2.2 *
          Pstd (threeRead a p.1 p.2.1 p.2.2 ⁻¹' decodedGrid m)) (w,z,u)
        ∂mCircle ∂mCircle ∂mCircle := by
  refine Eq.trans ?_ ((three ha hb (gridTest_meas n m)).trans ?_)
  · rw [← lintegral_indicator (goodGrid_meas _)]
    apply lintegral_congr_ae
    filter_upwards [regular_ae] with x hx
    by_cases h : x ∈ goodGrid m
    · have hh : (record ha hb x).1 ∈ decodedGrid m := (decoded_iff m hx).mpr h
      simp only [indicator_of_mem h,gridTest,indicator_of_mem hh,Pi.one_apply,mul_one]
      rfl
    have hh : (record ha hb x).1 ∉ decodedGrid m := mt (decoded_iff m hx).mp h
    simp only [indicator_of_notMem h,gridTest,indicator_of_notMem hh,mul_zero,lintegral_zero]
  refine lintegral_congr fun w => lintegral_congr fun z => lintegral_congr fun u => ?_
  by_cases h : (w,z,u) ∈ spread n
  · simp only [gridTest,indicator_of_mem h,Pi.one_apply,one_mul]
    rw [← lintegral_indicator_one (threeRead_meas a w z u (decoded_meas m))]
    congr 1
  simp only [gridTest,indicator_of_notMem h,zero_mul,lintegral_zero,mul_zero]


theorem separated_prod (n : ℕ) (μ : Measure B) [IsFiniteMeasure μ] :
    separatedCube n μ = (μ.prod (μ.prod μ)) (spread n) := by
  rw [← lintegral_indicator_one (spread_meas n),
    lintegral_prod _ (measurable_one.indicator (spread_meas n)).aemeasurable]
  exact lintegral_congr fun w => (lintegral_prod _
    ((measurable_one.indicator (spread_meas n)).comp
      (measurable_prodMk_left (x := w))).aemeasurable).symm

theorem cube_meas (n : ℕ) {M : Ω → FiniteMeasure B} (hm : Measurable M) :
    Measurable fun x => separatedCube n (M x : Measure B) := by
  simp_rw [separated_prod]
  have ht : Measurable (fun x => (M x).prod (M x)) :=
    (FiniteMeasure.measurable_fun_prod.comp (hm.prodMk hm)).subtype_mk
  exact (Measure.measurable_coe (spread_meas n)).comp
    (FiniteMeasure.measurable_fun_prod.comp (hm.prodMk ht))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioGrid -/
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
local instance bCountPalmTrioGrid : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioGrid : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioGrid : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioGrid : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem grid_cube (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ m : ℕ, ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      (∫⁻ x in goodGrid m, separatedCube n (scaledChaos ha hb x : Measure B) ∂Pstd) ≤
        C * ENNReal.ofReal (exp (3/64*(m:ℝ))) := by
  obtain ⟨C,hC,h⟩ := three_density n
  refine ⟨C * ENNReal.ofReal (1/2)^3 * ENNReal.ofReal (exp (3/64*4)),by finiteness,?_⟩
  intro m a ha hb hd
  have hs (x : Ω) : separatedCube n (scaledChaos ha hb x : Measure B) =
      (criticalScale a:ℝ≥0∞)^3 * separatedCube n (sub_limit ha hb x : Measure B) := by
    haveI : IsFiniteMeasure ((criticalScale a:ℝ≥0∞) • (sub_limit ha hb x : Measure B)) :=
      inferInstanceAs (IsFiniteMeasure (scaledChaos ha hb x : Measure B))
    change separatedCube n ((criticalScale a:ℝ≥0∞) • (sub_limit ha hb x : Measure B)) = _
    rw [separated_prod,separated_prod,Measure.prod_smul_left,Measure.prod_smul_left,
      Measure.prod_smul_right]
    simp only [Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul]
    ring
  simp_rw [hs]
  rw [lintegral_const_mul' _ _ (by finiteness),separated_root]
  let T := C * ENNReal.ofReal (2-a)^3 * ENNReal.ofReal (exp (3/64*(m+4)))
  refine le_trans (b := (criticalScale a:ℝ≥0∞)^3 * (∫⁻ _ : B, ∫⁻ _ : B, ∫⁻ _ : B, T
      ∂mCircle ∂mCircle ∂mCircle)) (mul_le_mul_of_nonneg_left
        (lintegral_mono fun w => lintegral_mono fun z => lintegral_mono fun u => ?_) (zero_le _)) ?_
  · by_cases hw : (w,z,u) ∈ spread n
    · rw [indicator_of_mem hw]
      exact h m ha hb hd w z u hw
    rw [indicator_of_notMem hw]
    exact zero_le _
  simp only [T,lintegral_const,measure_univ,mul_one]
  rw [mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,← scale_cancel hb, mul_pow]
  exact le_of_eq (by ac_rfl)


theorem fractional_bound {X : ℝ≥0∞} (hX : X ≠ ∞) {h : ℝ} (hp : 0 ≤ h) :
    X ^ (3/4:ℝ) ≤ ENNReal.ofReal (exp h) + ENNReal.ofReal (exp (-h/4))*X := by
  by_cases hz : X = 0
  · rw [hz,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 3/4)]
    exact zero_le _
  have hr := ENNReal.toReal_pos hz hX
  have he : X = ENNReal.ofReal (exp (log X.toReal)) := by
    rw [exp_log hr,ENNReal.ofReal_toReal hX]
  conv_lhs => rw [he,ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
  rcases le_total (log X.toReal) h with ht|ht
  · exact le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))
  refine le_add_left ?_
  conv_rhs => rw [he,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

def gridDebt (x : Ω) := ∑' i, gridCharge i x

theorem gridDebt_meas : Measurable gridDebt := Measurable.ennreal_tsum gridCharge_meas

theorem gridDebt_finite : (∫⁻ x, gridDebt x ∂Pstd) ≠ ∞ := by
  unfold gridDebt
  rw [lintegral_tsum (fun i => (gridCharge_meas i).aemeasurable)]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum gridCharge_estimate)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top slack_sum.tsum_ofReal_ne_top ENNReal.ofReal_ne_top

theorem debt_fails {x : Ω} {m : ℕ} (h : x ∉ goodGrid m) :
    ENNReal.ofReal (exp m) ≤ gridDebt x := by
  unfold goodGrid at h
  simp only [mem_setOf_eq] at h
  push Not at h
  obtain ⟨j,i,hi⟩ := h
  refine le_trans ?_ ((gridCharge_lower j i x).trans (ENNReal.le_tsum (f := fun j => gridCharge j x) j))
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioFirst -/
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
local instance bCountPalmTrioFirst : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioFirst : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioFirst : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioFirst : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]


def allowance (m : ℕ) := ENNReal.ofReal (exp (1/4-(m:ℝ)/4))

theorem first_grid {x : Ω} (hx : ∃ m, x ∈ goodGrid m) {F : Ω → ℝ≥0∞} (hf : F x ≠ ∞) :
    (F x)^(3/4:ℝ) ≤ 1 + gridDebt x + ∑' m : ℕ, allowance m * (goodGrid m).indicator F x := by
  classical
  let m := Nat.find hx
  have hm : x ∈ goodGrid m := Nat.find_spec hx
  refine le_trans ?_ (add_le_add (le_refl _) (ENNReal.le_tsum
    (f := fun i => allowance i * (goodGrid i).indicator F x) m))
  dsimp only
  rw [indicator_of_mem hm]
  cases h : m with
  | zero =>
    have hh := fractional_bound hf (le_refl (0:ℝ))
    rw [exp_zero,ENNReal.ofReal_one] at hh
    refine hh.trans (add_le_add (le_add_right le_rfl) (mul_le_mul_of_nonneg_right ?_ (zero_le _)))
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by norm_num))
  | succ j =>
    have hn : x ∉ goodGrid j := Nat.find_min hx (show j < m by omega)
    refine (fractional_bound hf (Nat.cast_nonneg j)).trans ?_
    refine add_le_add (le_add_left (debt_fails hn)) ?_
    rw [allowance,Nat.cast_succ,show (1:ℝ)/4 - (j+1)/4 = -j/4 by ring]

theorem allowance_sum :
    (∑' m : ℕ, allowance m * ENNReal.ofReal (exp (3/64*(m:ℝ)))) ≠ ∞ := by
  have hs : Summable (fun m : ℕ => exp (1/4) * exp (-(13:ℝ)/64) ^ m) :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))).mul_left _
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun m => ?_)
  rw [allowance,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_nat_mul,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioMoment -/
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
local instance bCountPalmTrioMoment : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioMoment : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioMoment : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioMoment : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem fractional_moment {C : ℝ≥0∞} (hc : C ≠ ∞) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {F : Ω → ℝ≥0∞}, Measurable F → (∀ x, F x ≠ ∞) →
      (∀ m : ℕ, (∫⁻ x in goodGrid m, F x ∂Pstd) ≤ C * ENNReal.ofReal (exp (3/64*(m:ℝ)))) →
      (∫⁻ x, (F x)^(3/4:ℝ) ∂Pstd) ≤ D := by
  refine ⟨1 + (∫⁻ x, gridDebt x ∂Pstd) +
    C * (∑' m : ℕ, allowance m * ENNReal.ofReal (exp (3/64*(m:ℝ)))),
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,gridDebt_finite⟩,
      ENNReal.mul_ne_top hc allowance_sum⟩,?_⟩
  intro F hm hf h
  have hg (m) : Measurable (fun x => allowance m * (goodGrid m).indicator F x) :=
    measurable_const.mul (hm.indicator (goodGrid_meas m))
  refine (lintegral_mono_ae (goodGrid_ae.mono fun x hx => first_grid hx (hf x))).trans ?_
  rw [lintegral_add_left (measurable_const.add gridDebt_meas),lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_tsum (fun m => (hg m).aemeasurable),
    ← ENNReal.tsum_mul_left]
  apply add_le_add le_rfl
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [lintegral_const_mul _ (hm.indicator (goodGrid_meas m)),lintegral_indicator (goodGrid_meas m),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h m) (zero_le _)

theorem separated_moment (n : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      (∫⁻ x, (separatedCube n (scaledChaos ha hb x : Measure B))^(3/4:ℝ) ∂Pstd) ≤ D := by
  obtain ⟨C,hC,h⟩ := grid_cube n
  obtain ⟨D,hD,hd⟩ := fractional_moment hC
  refine ⟨D,hD,?_⟩
  intro a ha hb hh
  refine hd (cube_meas n (scaled_meas ha hb)) ?_ (fun m => h m ha hb hh)
  intro x
  rw [separated_prod]
  exact measure_ne_top _ _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioDraw -/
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
local instance bCountPalmTrioDraw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioDraw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioDraw : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioDraw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem spread_iff (n : ℕ) (p : Points) :
    p ∈ spread n ↔ exp (-(n:ℝ)) ≤ spacing p := by
  simp only [spread,apart,mem_setOf_eq,spacing,le_min_iff,Subtype.dist_eq,dist_eq_norm]
  rw [norm_sub_rev p.1.val p.2.1.val,norm_sub_rev p.1.val p.2.2.val,
    norm_sub_rev p.2.1.val p.2.2.val]

theorem cube_draw (n : ℕ) (μ : FiniteMeasure B) :
    separatedCube n (μ : Measure B) =
      ((μ : Measure B) univ)^3 * iid (convertLength μ) (spread n) := by
  rw [separated_prod]
  by_cases hz : μ = 0
  · subst μ
    simp
  have he : finite (convertLength μ) ≠ 0 := by
    intro h
    have hh := length_mass (convertLength μ)
    rw [convertLength,pack_length] at hh
    have hm : (μ : Measure B) univ = 0 := by
      rw [hh]
      change (finite (convertLength μ)).toMeasure univ = 0
      rw [h];rfl
    exact hz (Subtype.ext (Measure.measure_univ_eq_zero.mp hm))
  have hp : (μ : Measure B) univ ≠ 0 := fun h => hz (Subtype.ext (Measure.measure_univ_eq_zero.mp h))
  rw [iid_normalized he,convertLength,pack_length]
  dsimp only
  simp only [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul]
  rw [show ∀ a b : ℝ≥0∞, a^3*(a⁻¹*(a⁻¹*(a⁻¹*b))) = (a*a⁻¹)^3*b from by intros;ring,
    ENNReal.mul_inv_cancel hp (measure_ne_top _ _),one_pow,one_mul]

def apartDraw (n : ℕ) (μ : FiniteMeasure B) :=
  iid (convertLength μ) (spread n)

theorem apartDraw_meas (n : ℕ) : Measurable (apartDraw n) :=
  (Measure.measurable_coe (spread_meas n)).comp (iid.measurable.comp convert_meas)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioWeight -/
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
local instance bCountPalmTrioWeight : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioWeight : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioWeight : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioWeight : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem draw_le (n : ℕ) (μ : FiniteMeasure B) :
    apartDraw n μ ≤ 1 := prob_le_one

theorem draw_power (n : ℕ) (μ : FiniteMeasure B) :
    ((μ : Measure B) univ)^(9/4:ℝ) * apartDraw n μ ≤
      (separatedCube n (μ : Measure B))^(3/4:ℝ) := by
  rw [cube_draw,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),
    ← ENNReal.rpow_natCast_mul,show ((3:ℕ):ℝ)*(3/4)=9/4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  nth_rw 1 [← ENNReal.rpow_one (apartDraw n μ)]
  exact ENNReal.rpow_le_rpow_of_exponent_ge (draw_le n μ) (by norm_num)

def weightedDraw (n : ℕ) (q : ℝ) (μ : FiniteMeasure B) :=
  ((μ : Measure B) univ)^q * apartDraw n μ

theorem draw_large (n : ℕ) {q h : ℝ} (hq : q ≤ 17/8) (hh : 0 ≤ h)
    {μ : FiniteMeasure B} (hm : ENNReal.ofReal (exp h) ≤ (μ : Measure B) univ) :
    weightedDraw n q μ ≤ ENNReal.ofReal (exp (-h/8)) *
      (separatedCube n (μ : Measure B))^(3/4:ℝ) := by
  have h1 : 1 ≤ (μ : Measure B) univ := (ENNReal.one_le_ofReal.mpr (one_le_exp hh)).trans hm
  have hu : ((μ : Measure B) univ)^(-(1/8):ℝ) ≤ ENNReal.ofReal (exp (-h/8)) := by
    have hx := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hm (by norm_num : (0:ℝ) ≤ 1/8))
    rwa [← ENNReal.rpow_neg,← ENNReal.rpow_neg,ENNReal.ofReal_rpow_of_pos (exp_pos h),
      ← exp_mul,show h * -(1/8) = -h/8 by ring] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (draw_power n μ) (zero_le _))
  rw [weightedDraw,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  refine (ENNReal.rpow_le_rpow_of_exponent_le h1 hq).trans ?_
  rw [show (17/8:ℝ) = -(1/8) + 9/4 by norm_num,
    ENNReal.rpow_add _ _ (zero_lt_one.trans_le h1).ne' (measure_ne_top _ _)]
  exact mul_le_mul_of_nonneg_right hu (zero_le _)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioTail -/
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
local instance bCountPalmTrioTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioTail : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

theorem charge_window {a : ℝ} (ha : 0 < a) (hb : a < 2) (hd : 2-a ≤ 1/128) :
    2 * boundaryCharge a / a ∈ Icc (2:ℝ) (17/8) := by
  unfold boundaryCharge
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

def aboveMass (h : ℝ) (μ : FiniteMeasure B) : Prop :=
  ENNReal.ofReal (exp h) ≤ (μ : Measure B) univ

theorem weighted_tail (n : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      ∀ h : ℝ, 0 ≤ h →
        (∫⁻ x in {x | aboveMass h (scaledChaos ha hb x)},
          weightedDraw n (2 * boundaryCharge a / a) (scaledChaos ha hb x) ∂Pstd) ≤
        ENNReal.ofReal (exp (-h/8)) * D := by
  obtain ⟨D,hD,hd⟩ := separated_moment n
  refine ⟨D,hD,?_⟩
  intro a ha hb hs h hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd ha hb hs) (zero_le _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral {x | aboveMass h (scaledChaos ha hb x)} _)
  have hm : Measurable (fun x => (scaledChaos ha hb x : Measure B) univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp (scaled_meas ha hb))
  exact setLIntegral_mono' (measurableSet_le measurable_const hm)
    (fun _ hx => draw_large n (charge_window ha hb hs).2 hh hx)

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioSlab -/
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
local instance bCountPalmTrioSlab : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioSlab : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioSlab : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioSlab : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change

def slab (n : ℕ) : Set State :=
  {z | exp (-(n:ℝ)) ≤ CriticalLocalization.mass z ∧ exp (-(n:ℝ)) ≤ spacing (marks z.2)}

theorem slab_meas (n : ℕ) : MeasurableSet (slab n) := by
  apply IsClosed.measurableSet
  exact (isClosed_le continuous_const mass_cont).inter
    (isClosed_le continuous_const (spacing_cont.comp (marks_cont.comp continuous_snd)))

theorem spacing_cyclic (t : Triple) {w : Points} (hw : distinct w) :
    spacing (marks (cyclic t w)) = spacing w := by
  rcases cyclic_cases t hw with h|h
  · exact congrArg spacing h.symm
  · conv_rhs => rw [h]
    simp only [spacing,swap,dist_comm (marks (cyclic t w)).2.2 (marks (cyclic t w)).2.1]
    exact min_left_comm _ _ _

theorem scaled_distinct {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, ∀ᵐ w ∂iid (convertLength (scaledChaos ha hb x)), distinct w := by
  filter_upwards [sub_atomless ha hb,sub_positive_open ha hb isOpen_univ univ_nonempty]
    with x hx hp
  rw [convert_scaled,nearLength,iid_dilate_all (criticalScale_pos hb)]
  haveI := convert_diffuse (sub_limit ha hb x)
  apply distinct_ae (ν := convertLength (sub_limit ha hb x))
  intro hz
  have he := length_mass (convertLength (sub_limit ha hb x))
  rw [hz,convertLength,pack_length] at he
  exact hp.ne' he

theorem slab_scale (n : ℕ) (s c : ℝ) {μ : FiniteMeasure B}
    (hd : ∀ᵐ w ∂iid (convertLength μ), distinct w) (y : H0) :
    (∫⁻ w, (slab n).indicator (fun _ => (1:ℝ≥0∞))
      ((localCode y,dilate (multiplier s c) (convertLength μ)),cyclic target w)
      ∂iid (dilate (multiplier s c) (convertLength μ))) ≤
      ENNReal.ofReal (exp ((n+s*c)* (9/4:ℝ))) *
        (separatedCube n (μ : Measure B))^(3/4:ℝ) := by
  rw [iid_dilate_all (multiplier_pos s c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (draw_power n μ) (zero_le _))
  rw [← mul_assoc,apartDraw,← setLIntegral_one (s := spread n),← lintegral_indicator (spread_meas n),
    ← lintegral_const_mul _ (measurable_const.indicator (spread_meas n))]
  apply lintegral_mono_ae
  filter_upwards [hd] with w hw
  rw [indicator]
  split_ifs with h
  · have he := h.1
    have hs := h.2
    simp only [spacing_cyclic target hw] at hs
    rw [indicator_of_mem ((spread_iff n w).mpr hs),mul_one]
    change exp (-(n:ℝ)) ≤ ((finite (dilate (multiplier s c) (convertLength μ))).mass : ℝ) at he
    have hu := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_coe_nnreal,FiniteMeasure.ennreal_mass,← length_mass,length_dilate,
      convertLength,pack_length,Measure.smul_apply,smul_eq_mul] at hu
    have ht := mul_le_mul_of_nonneg_left hu (zero_le (ENNReal.ofReal (exp (n:ℝ))))
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,add_neg_cancel,exp_zero,
      ENNReal.ofReal_one,← mul_assoc,show (multiplier s c : ℝ≥0∞) =
        ENNReal.ofReal (exp (s*c)) from by rw [← ENNReal.ofReal_coe_nnreal];rfl,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add] at ht
    have hh := ENNReal.rpow_le_rpow ht (by norm_num : (0:ℝ) ≤ 9/4)
    rwa [ENNReal.one_rpow,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul] at hh
  · exact zero_le _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioSlice -/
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
local instance bCountPalmTrioSlice : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioSlice : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioSlice : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioSlice : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
open TwoCharge SequenceLaw
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

abbrev nearJ := dilate (criticalScale a) ∘ radialJ ha hb

theorem nearJ_meas : Measurable (nearJ ha hb) :=
  (continuous_dilate (criticalScale a)).measurable.comp (radialJ_meas ha hb)

def nearSlice (c : ℝ) := orderedLocal target (sliceLaw (boundaryCharge a) c (nearJ_meas ha hb))

theorem slice_chaos (c : ℝ) :
    ∀ᵐ x ∂Pstd, nearJ ha hb (common (boundaryCharge a) c x) =
      dilate (multiplier (ModeChange.speed (boundaryCharge a) a) c)
        (convertLength (scaledChaos ha hb x)) := by
  have hs := scaled_shift (radialJ_shift ha hb) (criticalScale a) c
  rw [standard_source] at hs
  filter_upwards [hs,unshifted_chaos ha hb] with x hx he
  rw [nearJ,hx,Function.comp_apply,he,convert_scaled]
  rfl

theorem slab_estimate (n : ℕ) (c : ℝ) :
    (nearSlice ha hb c).toMeasure (slab n) ≤
      ENNReal.ofReal (exp (((n:ℝ)+ModeChange.speed (boundaryCharge a) a*c)*(9/4:ℝ))) *
        ∫⁻ x, (separatedCube n (scaledChaos ha hb x : Measure B))^(3/4:ℝ) ∂Pstd := by
  let F := (slab n).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator (slab_meas n)
  have hm : Measurable (fun x : DiskPair => markTest target F (localCode x.1,x.2)) :=
    (markTest_meas target hf).comp ((measurable_localCode.comp measurable_fst).prodMk measurable_snd)
  unfold markTest at hm
  rw [← setLIntegral_one (slab n),← lintegral_indicator (slab_meas n),
    nearSlice,orderedLocal_test target _ hf,slice_common (charge_positive ha),standard_source,
    lintegral_map hm ((record_measurable (nearJ_meas ha hb)).comp (common_meas _ _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [slice_chaos ha hb c,scaled_distinct ha hb] with x hx hd
  change markTest target F (localCode (common (boundaryCharge a) c x),
    nearJ ha hb (common (boundaryCharge a) c x)) ≤ _
  rw [hx]
  exact slab_scale n _ c hd _

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmTrioDecay -/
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
local instance bCountPalmTrioDecay : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmTrioDecay : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmTrioDecay : Nonempty B := ⟨unitMark⟩
local instance probPalmTrioDecay : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
open TwoCharge SequenceLaw
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem cushion {a : ℝ} (ha : 0 < a) (hb : a < 2) (hs : 2-a ≤ 1/128) :
    1/8 ≤ ModeChange.speed (boundaryCharge a) a * (9/4) - (boundaryCharge a)^2 := by
  have ht := (div_le_iff₀ ha).mp (charge_window ha hb hs).2
  have hl := charge_lower ha
  have hu : 1 ≤ ModeChange.speed (boundaryCharge a) a := by
    unfold ModeChange.speed
    nlinarith
  have he : (boundaryCharge a)^2 ≤ 17/8 * ModeChange.speed (boundaryCharge a) a := by
    unfold ModeChange.speed
    nlinarith [mul_le_mul_of_nonneg_right ht (charge_positive ha).le]
  linarith

def falling (c : ℝ) := exp (-|c|/8)

theorem falling_integrable : Integrable falling := by
  apply integrableOn_univ.mp
  rw [← (Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ)]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/8) 0).congr_fun ?_ measurableSet_Iic
    intro c hc
    rw [falling,abs_of_nonpos hc]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1/8:ℝ) < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro c hc
    rw [falling,abs_of_pos hc]
    ring_nf

theorem slab_decay (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/128 →
      ∀ c : ℝ, exp (-(boundaryCharge a)^2*c) * (nearSlice ha hb c).toMeasure.real (slab n)
        ≤ C * falling c := by
  obtain ⟨D,hD,hd⟩ := separated_moment n
  refine ⟨1 + exp ((n:ℝ)*(9/4)) * D.toReal,by positivity,?_⟩
  intro a ha hb hs c
  rw [add_mul,one_mul]
  rcases le_total 0 c with hc|hc
  · refine le_trans ?_ (le_add_of_nonneg_right (by unfold falling;positivity))
    have ht := charge_lower ha
    have he : (nearSlice ha hb c).toMeasure.real (slab n) ≤ 1 := by
      exact (measureReal_le_one (μ := (nearSlice ha hb c).toMeasure) (s := slab n))
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le he) ?_
    rw [falling,abs_of_nonneg hc,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (boundaryCharge a)^2 by nlinarith) hc]
  · refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)
      ((slab_estimate ha hb n c).trans (mul_le_mul_of_nonneg_left (hd ha hb hs) (zero_le _)))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at he
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add,falling,abs_of_nonpos hc,mul_right_comm,← exp_add]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonpos_right (cushion ha hb hs) hc]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
