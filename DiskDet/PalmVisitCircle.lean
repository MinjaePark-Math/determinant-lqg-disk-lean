import DiskDet.PalmVisitFlux

/-! ## PalmVisitLength -/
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
local instance bCountPalmVisitLength : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitLength : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitLength : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitLength : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev
namespace MarkLimit
open RadialWeak

open Real

namespace Block
variable {S I J : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

theorem gateRate_bound (n : ℕ) (w : B) {b : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M)
    {e : ℝ} (he : 0 < e) (k : ℕ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/64) :
    ‖gateRate n w b e k d‖ ≤ visitFactor n e * (visitCost n w (visitLevel n M e) k).toReal := by
  have hh : |d| ≤ 1/64 := by rwa [abs_of_pos hd]
  have h := visitFlux_real n w hb he k hh
  have h' := visitFlux_real n w hb he k (show |-d| ≤ 1/64 by rwa [abs_neg])
  rw [neg_neg,abs_neg,abs_of_pos hd] at h'
  rw [abs_of_pos hd] at h
  rw [Real.norm_eq_abs,gateRate_eq,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  constructor <;> linarith

theorem visit_expenses : rayExpenses := by
  intro n w b M hb
  filter_upwards [self_mem_nhdsWithin] with e he
  have hp : 0 < e := he
  have hs := visit_summable n w (visitLevel_nonneg n hb hp)
  refine ⟨_,hs.mul_left (visitFactor n e),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/64)).filter_mono nhdsWithin_le_nhds] with d hd hu k
  exact gateRate_bound n w hb hp k hd hu

theorem visit_off (m : ℕ) {a : ℕ → ℝ} (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) : offLimit m a :=
  off_of_expenses visit_expenses m hb ht

open PerimeterDraw ModeChange CriticalLocalization NearCritical
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open SubcriticalRadial ModeChange.Subcritical Sobolev.Change
variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)

theorem visit_length (ht : Tendsto a atTop (𝓝 2)) :
    ∃ V : Ω → Perimeter, Measurable V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V ∧
      (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) := by
  exact length_of_expenses ha hb ht visit_expenses

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitInterleave -/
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
local instance bCountPalmVisitInterleave : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitInterleave : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitInterleave : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitInterleave : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def weave (a b : ℕ → ℝ) (j : ℕ) := if j%2 = 0 then a (j/2) else b (j/2)

theorem weave_even (a b : ℕ → ℝ) (j : ℕ) : weave a b (2*j) = a j := by
  rw [weave,if_pos (by omega),show 2*j/2 = j by omega]

theorem weave_odd (a b : ℕ → ℝ) (j : ℕ) : weave a b (2*j+1) = b j := by
  rw [weave,if_neg (by omega),show (2*j+1)/2 = j by omega]

theorem weave_limit {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 2)) (hb : Tendsto b atTop (𝓝 2)) :
    Tendsto (weave a b) atTop (𝓝 2) := by
  have hh : Tendsto (fun j : ℕ => j/2) atTop atTop := by
    refine tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨2*m,fun j hj => ?_⟩
    omega
  intro s hs
  rw [Filter.mem_map]
  filter_upwards [Filter.mem_map.mp ((ha.comp hh) hs),Filter.mem_map.mp ((hb.comp hh) hs)] with j hj hk
  change weave a b j ∈ s
  unfold weave
  split
  · exact hj
  exact hk

theorem subseq_prob {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {V : Ω → X}
    (h : CriticalLength.InProbability Pstd Y V) {u : ℕ → ℕ} (hu : StrictMono u) :
    CriticalLength.InProbability Pstd (fun j => Y (u j)) V :=
  fun v hv => h (u ∘ v) (hu.comp hv)

theorem prob_ae_unique {X : Type*} [TopologicalSpace X] [T2Space X]
    {Y : ℕ → Ω → X} {V W : Ω → X}
    (hv : CriticalLength.InProbability Pstd Y V)
    (hw : CriticalLength.InProbability Pstd Y W) : V =ᵐ[Pstd] W := by
  obtain ⟨u,hu,hh⟩ := hv id strictMono_id
  obtain ⟨v,hv',hk⟩ := hw u hu
  filter_upwards [hh,hk] with x hx hy
  exact tendsto_nhds_unique (hx.comp hv'.tendsto_atTop) hy

theorem seq_joint {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 2)
    (hta : Tendsto a atTop (𝓝 2)) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i < 2)
    (htb : Tendsto b atTop (𝓝 2)) :
    ∃ V : Ω → Perimeter, CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (ha' i)) V ∧
      CriticalLength.InProbability Pstd (fun i => nearLength (hb i) (hb' i)) V := by
  have hp (i) : 0 < weave a b i := by unfold weave;split <;> first | exact ha _ | exact hb _
  have hs (i) : weave a b i < 2 := by unfold weave;split <;> first | exact ha' _ | exact hb' _
  obtain ⟨V,_,h,_⟩ := visit_length hp hs (weave_limit hta htb)
  have heq {x y : ℝ} (h : x = y) (hx : 0 < x) (hx' : x < 2) (hy : 0 < y) (hy' : y < 2) :
      nearLength hx hx' = nearLength hy hy' := by subst y;rfl
  refine ⟨V,?_,?_⟩
  · have hh := subseq_prob h (u := fun i => 2*i) (by intro i j hij;dsimp;omega)
    rwa [show (fun j => nearLength (hp (2*j)) (hs (2*j))) = (fun j => nearLength (ha j) (ha' j)) from
      funext fun j => heq (weave_even a b j) _ _ _ _] at hh
  have hh := subseq_prob h (u := fun i => 2*i+1) (by intro i j hij;dsimp;omega)
  rwa [show (fun j => nearLength (hp (2*j+1)) (hs (2*j+1))) = (fun j => nearLength (hb j) (hb' j)) from
    funext fun j => heq (weave_odd a b j) _ _ _ _] at hh
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitCommon -/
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
local instance bCountPalmVisitCommon : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitCommon : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitCommon : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitCommon : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def radialEndpoint (V : Ω → Perimeter) :=
  Measurable V ∧ (∀ᵐ x ∂Pstd, finite (V x) ≠ 0 ∧ NoAtoms (finite (V x)).toMeasure) ∧
    ∀ {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2), Tendsto a atTop (𝓝 2) →
      CriticalLength.InProbability Pstd (fun i => nearLength (ha i) (hb i)) V

def approach (i : ℕ) : ℝ := 2 - 1 / ((i:ℝ) + 1)

theorem approach_pos (i : ℕ) : 0 < approach i := by
  unfold approach
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp : (1:ℝ) ≤ i + (1:ℝ))]

theorem approach_lt (i : ℕ) : approach i < 2 := sub_lt_self _ (by positivity)

theorem approach_limit : Tendsto approach atTop (𝓝 2) := by
  simpa only [approach,sub_zero] using
    (show Tendsto (fun i : ℕ => (1:ℝ)/(i+1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_sub 2

theorem radial_endpoint : ∃ V, radialEndpoint V := by
  obtain ⟨V,hv,hh,hp⟩ := visit_length approach_pos approach_lt approach_limit
  refine ⟨V,hv,hp,?_⟩
  intro a ha hb ht
  obtain ⟨W,hw,h⟩ := seq_joint approach_pos approach_lt approach_limit ha hb ht
  haveI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  have he := prob_ae_unique hh hw
  intro u hu
  obtain ⟨v,hv',hl⟩ := h u hu
  refine ⟨v,hv',?_⟩
  filter_upwards [he,hl] with x hx hl'
  rwa [hx]

theorem radial_unique {V W : Ω → Perimeter} (hv : radialEndpoint V) (hw : radialEndpoint W) :
    V =ᵐ[Pstd] W := by
  haveI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  exact prob_ae_unique (hv.2.2 approach_pos approach_lt approach_limit)
    (hw.2.2 approach_pos approach_lt approach_limit)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitTest -/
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
local instance bCountPalmVisitTest : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitTest : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitTest : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitTest : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem test_cont (g : C(B,ℝ)) : Continuous (fun μ : FiniteMeasure B => value μ g) := by
  apply continuous_iff_continuousAt.2
  intro μ
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto (fun ν : FiniteMeasure B => ν) (𝓝 μ) (𝓝 μ) from tendsto_id) (BoundedContinuousFunction.mkOfCompact g)

def rawTest (g : C(B,ℝ)) (a r : ℝ) (x : Ω) :=
  (criticalScale a : ℝ) * RadialPairMoment.mass (RadialMeasure.base g) a r x

theorem rawTest_meas (g : C(B,ℝ)) (a r : ℝ) : Measurable (rawTest g a r) :=
  measurable_const.mul (measurable_approx a r).stronglyMeasurable.integral_prod_left'.measurable

theorem rawTest_pos (g : C(B,ℝ)) (a r : ℝ) (x : Ω) : 0 ≤ rawTest g a r x :=
  mul_nonneg (NNReal.coe_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem scale_test {a : ℝ} (ha : 0 < a) (hb : a < 2) (x : Ω) (g : C(B,ℝ)) :
    value (scaledChaos ha hb x) g = (criticalScale a : ℝ) * value (sub_limit ha hb x) g := by
  change (∫ z, g z ∂((criticalScale a : ℝ≥0∞) • (sub_limit ha hb x : Measure B))) = _
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]
  rfl

theorem rawTest_limit (g : C(B,ℝ)) (hg : ∀ z, 0 ≤ g z) {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Irad) (hl : Tendsto r atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun i => rawTest g a (r i)) atTop
      (fun x => value (scaledChaos ha hb x) g) := by
  apply (CriticalLength.inProbability_iff Pstd (fun i =>
    (rawTest_meas g a (r i)).aestronglyMeasurable)).mp
  intro u hu
  obtain ⟨v,hv,he⟩ := sub_converges ha hb r hr hl u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [he,regular_ae] with x hx hx'
  rw [scale_test]
  have ht := ((test_cont g).tendsto _).comp hx
  refine (ht.const_mul (criticalScale a:ℝ)).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg ((criticalScale a:ℝ) * ·) (pair_cutoff (a := a) g hg (hr _) hx')
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitTail -/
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
local instance bCountPalmVisitTail : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitTail : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitTail : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitTail : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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
theorem visit_pair {μ : Measure B} {f g : B → ℝ} {C : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hm : Measurable g)
    (h : ∀ z, f z ≤ C * g z) (h' : ∀ z, g z ≤ C * f z) :
    (∫ z, f z ∂μ) ≤ C * (∫ z, g z ∂μ) := by
  by_cases hi : Integrable g μ
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hf) (hi.const_mul C) (ae_of_all _ h)
  · have hn : ¬ Integrable f μ := by
      intro hfi
      apply hi
      apply (hfi.const_mul C).mono' hm.aestronglyMeasurable
      filter_upwards with z
      rw [Real.norm_of_nonneg (hg z)]
      exact h' z
    rw [integral_undef hn, integral_undef hi, mul_zero]

theorem raw_test_comparison (g : C(B,ℝ)) {a r : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ 2)
    (hr : ∀ i, r i ∈ Irad) (n : ℕ) :
    ∀ᵐ x ∂Pstd, ∃ C : ℝ, ∀ i,
      rawTest g (a i) (r i) (Readout.splice 1 0 n x) ≤ C * rawTest g (a i) (r i) x ∧
      rawTest g (a i) (r i) x ≤ C * rawTest g (a i) (r i) (Readout.splice 1 0 n x) := by
  filter_upwards [weighted_ae] with x hx
  obtain ⟨C,_,hc⟩ := uniform_delete n x hx
  have hm (b s : ℝ) (y : Ω) : Measurable (fun z => approx b s z y) := by
    have h := (measurable_approx b s).comp
      (show Measurable (fun z : B => (z,y)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  have hp (b s : ℝ) (y : Ω) (z : B) : 0 ≤ approx b s z y := (Real.exp_pos _).le
  refine ⟨C,fun i => ?_⟩
  have he := hc _ (ha i) (hb i) _ (hr i)
  unfold rawTest
  constructor
  · rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    exact visit_pair (hp _ _ _) (hp _ _ _) (hm _ _ _) (fun z => (he z).1) (fun z => (he z).2)
  · rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    exact visit_pair (hp _ _ _) (hp _ _ _) (hm _ _ _) (fun z => (he z).2) (fun z => (he z).1)
theorem raw_test_realization (g : C(B,ℝ)) (hg : ∀ z, 0 ≤ g z) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {Y : Ω → ℝ} (hy : CriticalLength.InProbability Pstd ((fun i x => value (scaledChaos (ha i) (hb i) x) g)) Y) :
    ∃ (b r : ℕ → ℝ), (∀ i, 0 < b i) ∧ (∀ i, b i < 2) ∧ (∀ i, r i ∈ Irad) ∧
      ∀ᵐ x ∂Pstd, Tendsto (fun i => rawTest g (b i) (r i) x) atTop (𝓝 (Y x)) := by
  obtain ⟨r,hr,hl⟩ := radii_exist
  obtain ⟨v,hv⟩ := error_diagonal (F := fun i j => rawTest g (a i) (r j))
    (G := (fun i x => value (scaledChaos (ha i) (hb i) x) g)) (fun i => rawTest_limit g hg (ha i) (hb i) hr hl)
  obtain ⟨u,hu,h⟩ := hv.exists_seq_tendsto_ae
  obtain ⟨w,hw',hw⟩ := hy u hu
  refine ⟨fun i => a (u (w i)),fun i => r (v (u (w i))),fun _ => ha _,fun _ => hb _,
    fun _ => hr _,?_⟩
  filter_upwards [h,hw] with x hx hx'
  have hh := (hx.comp hw'.tendsto_atTop).add hx'
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh
theorem test_zero_one (g : C(B,ℝ)) (hg : ∀ z, 0 ≤ g z) {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    {Y : Ω → ℝ} (hy : CriticalLength.InProbability Pstd ((fun i x => value (scaledChaos (ha i) (hb i) x) g)) Y) :
    Pstd {x | Y x = 0} = 0 ∨ Pstd {x | Y x = 0} = 1 := by
  obtain ⟨b,r,hp,hs,hr,hl⟩ := raw_test_realization g hg ha hb hy
  have hind : iIndep coordSigma Pstd :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hm (i : ℕ) : Measurable (rawTest g (b i) (r i)) := rawTest_meas _ _ _
  apply ChartLimit.zero_one_of_tail_versions Pstd coordSigma
    (fun j => (measurable_pi_apply j).comap_le) hind
  intro n
  let T := {x | Tendsto (fun k => rawTest g (b k) (r k) x) atTop (𝓝 0)}
  have ht : MeasurableSet T := measurableSet_tendsto (𝓝 0) hm
  refine ⟨Readout.splice 1 0 n ⁻¹' T, ht.preimage (delete_measurable n), ?_⟩
  filter_upwards [hl,raw_test_comparison g hp (fun i => (hs i).le) hr n] with x hx hc
  obtain ⟨C,hc⟩ := hc
  apply propext
  change Y x = 0 ↔ Tendsto (fun k => rawTest g (b k) (r k) (Readout.splice 1 0 n x))
    atTop (𝓝 0)
  constructor
  · intro he
    rw [he] at hx
    exact squeeze_zero (fun _ => rawTest_pos g _ _ _) (fun k => (hc k).1)
      (by simpa only [mul_zero] using hx.const_mul C)
  · intro he
    exact tendsto_nhds_unique hx (squeeze_zero (fun _ => rawTest_pos g _ _ _)
      (fun k => (hc k).2) (by simpa only [mul_zero] using he.const_mul C))


end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitArc -/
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
local instance bCountPalmVisitArc : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitArc : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitArc : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitArc : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem arc_lower {a : ℝ} (ha : 0 < a) (hb : a < 2) {s : Set B} (hs : MeasurableSet s) :
    ENNReal.ofReal (1-exp (-((2-a)*1))) * mCircle s ≤
      ∫⁻ x, (sub_limit ha hb x : Measure B) (confined (1+4) x ∩ s) ∂Pstd := by
  let F := (Prod.fst ⁻¹' s).indicator (safeRoot 1 (2-a))
  have hf : Measurable F := (safeRoot_meas _ _).indicator (measurable_fst hs)
  have h (x : Ω) : (∫⁻ z, F (DiskDet.TripleAction.rays.cleared a 1 (x,z))
      ∂(sub_limit ha hb x : Measure B)) ≤
      (sub_limit ha hb x : Measure B) (confined (1+4) x ∩ s) := by
    have he := confined_clear 1 ha.le hb.le (r := 1) ⟨zero_le_one,le_rfl⟩ x
      ((sub_limit ha hb x : Measure B).restrict s)
    rw [Measure.restrict_apply (confined_meas _ _),← lintegral_indicator hs] at he
    refine le_trans (lintegral_mono ?_) he
    intro z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact (indicator_of_mem (show DiskDet.TripleAction.rays.cleared a 1 (x,z) ∈
        Prod.fst ⁻¹' s from hz) _).le
    rw [indicator_of_notMem hz]
    exact (indicator_of_notMem (show DiskDet.TripleAction.rays.cleared a 1 (x,z) ∉
      Prod.fst ⁻¹' s from hz) _).le
  refine le_trans ?_ (lintegral_mono h)
  rw [DiskDet.TripleAction.rays.rooted_integral ha hb hf,← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral s _)
  refine setLIntegral_mono' hs (fun z hz => ?_)
  refine le_trans (ray_lower 1 (sub_pos.mpr hb).le z) ?_
  rw [← safeRoot_mean]
  exact lintegral_mono fun x => (indicator_of_mem
    (show DiskDet.TripleAction.rays.seen (x,z) ∈ Prod.fst ⁻¹' s from hz) _).ge

theorem arc_scaled {a : ℝ} (ha : 0 < a) (hb : a < 2) (h : 1 ≤ a)
    {s : Set B} (hs : MeasurableSet s) :
    ENNReal.ofReal (1/4) * mCircle s ≤
      ∫⁻ x, (scaledChaos ha hb x : Measure B) (confined 5 x ∩ s) ∂Pstd := by
  have hp := sub_pos.mpr hb
  change _ ≤ ∫⁻ x, (criticalScale a:ℝ≥0∞) * (sub_limit ha hb x : Measure B) (confined 5 x ∩ s) ∂Pstd
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,show (5:ℝ) = 1+4 by norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (arc_lower ha hb hs) (zero_le _))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  rw [show (criticalScale a:ℝ≥0∞) = ENNReal.ofReal (1/(2*(2-a))) by rfl,
    ← ENNReal.ofReal_mul (by positivity),mul_one,exp_neg,← one_div,div_mul_eq_mul_div]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity),one_mul,le_sub_comm,div_le_iff₀ (exp_pos _)]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (2-a))
    (by linarith : 0 ≤ 1-1/4*(2*(2-a)))
  nlinarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitClip -/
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
local instance bCountPalmVisitClip : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitClip : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitClip : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitClip : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def clipped {a : ℝ} (ha : 0 < a) (hb : a < 2) (g : C(B,ℝ)) (x : Ω) :=
  min (value (scaledChaos ha hb x) g) (wallValue ha hb 5 x)

theorem clipped_meas {a : ℝ} (ha : 0 < a) (hb : a < 2) (g : C(B,ℝ)) :
    Measurable (clipped ha hb g) :=
  (measurable_test _ (measurable_subtype_coe.comp (scaled_meas ha hb))
    (BoundedContinuousFunction.mkOfCompact g)).min (wallValue_meas ha hb _)

theorem clipped_pos {a : ℝ} (ha : 0 < a) (hb : a < 2) {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z) (x : Ω) :
    0 ≤ clipped ha hb g x := le_min (integral_nonneg hg) (wallValue_pos _ _ _ _)

theorem clipped_int {a : ℝ} (ha : 0 < a) (hb : a < 2) (hl : 3 ≤ a+a)
    {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z) : Integrable (clipped ha hb g) Pstd := by
  apply ((wall_two ha hb 5 hl).integrable (by norm_num)).mono'
    (clipped_meas ha hb g).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (clipped_pos ha hb hg x)]
  exact min_le_right _ _

theorem test_lower (μ : FiniteMeasure B) {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z)
    {s : Set B} (hs : MeasurableSet s) (h : ∀ z ∈ s, 1 ≤ g z) :
    (μ : Measure B).real s ≤ value μ g := by
  have hh : Integrable (s.indicator (fun _ => (1:ℝ))) (μ : Measure B) :=
    (integrable_const _).indicator hs
  have hv : (∫ z, s.indicator (fun _ => (1:ℝ)) z ∂(μ : Measure B)) = (μ : Measure B).real s := by
    rw [integral_indicator_const _ hs,smul_eq_mul,mul_one]
  rw [← hv]
  apply integral_mono hh (int_test μ g)
  intro z
  by_cases hz : z ∈ s
  · rw [indicator_of_mem hz];exact h z hz
  rw [indicator_of_notMem hz];exact hg z

theorem clipped_mean {a : ℝ} (ha : 0 < a) (hb : a < 2) (hl : 3 ≤ a+a)
    {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z) {s : Set B} (hs : MeasurableSet s) (h : ∀ z ∈ s, 1 ≤ g z) :
    1/4 * mCircle.real s ≤ ∫ x, clipped ha hb g x ∂Pstd := by
  have hi := clipped_int ha hb hl hg
  have he := (lintegral_ofReal_ne_top_iff_integrable hi.1
    (ae_of_all _ (clipped_pos ha hb hg))).mpr hi
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (clipped_pos ha hb hg)) hi.1,
    ← ENNReal.ofReal_le_iff_le_toReal he, ENNReal.ofReal_mul (by norm_num),ofReal_measureReal]
  refine (arc_scaled ha hb (by linarith) hs).trans (lintegral_mono fun x => ?_)
  let μ := (scaledChaos ha hb x : Measure B)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (confined 5 x ∩ s))]
  apply ENNReal.ofReal_le_ofReal
  exact le_min ((measureReal_mono inter_subset_right).trans
    (test_lower (scaledChaos ha hb x) hg hs h)) (measureReal_mono inter_subset_left)
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitChance -/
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
local instance bCountPalmVisitChance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitChance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitChance : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitChance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem clipped_chance {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z)
    {s : Set B} (hs : MeasurableSet s) (hsp : 0 < mCircle.real s) (h : ∀ z ∈ s, 1 ≤ g z) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a : ℝ} (ha : 0 < a) (hb : a < 2), 2-a ≤ 1/64 →
      1/8 * mCircle.real s ≤ ∫ x, min (clipped ha hb g x) r ∂Pstd := by
  obtain ⟨c,hc,hU⟩ := mixed_bound 5
  let R₀ := 8*(c.toReal+1) / mCircle.real s
  have hR : 0 < R₀ := by unfold R₀;positivity
  refine ⟨R₀,hR,?_⟩
  intro a ha hb hd
  have hl : 3 ≤ a+a := by linarith
  have hi := (wall_two ha hb 5 hl).integrable_sq
  have hm := clipped_mean ha hb hl hg hs h
  have hmin : Integrable (fun x => min (clipped ha hb g x) R₀) Pstd := by
    apply (integrable_const R₀).mono' ((clipped_meas ha hb g).min measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_min (clipped_pos ha hb hg x) hR.le)]
    exact min_le_right _ _
  have ht := hm.trans (integral_mono (clipped_int ha hb hl hg) (hmin.add (hi.div_const R₀))
    (show ∀ x, clipped ha hb g x ≤ min (clipped ha hb g x) R₀ + wallValue ha hb 5 x ^ 2 / R₀ from by
      intro x
      rcases le_total (clipped ha hb g x) R₀ with hx|hx
      · rw [min_eq_left hx]
        exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hR.le)
      have hw : clipped ha hb g x ≤ wallValue ha hb 5 x := min_le_right _ _
      rw [min_eq_right hx]
      refine le_trans ?_ (le_add_of_nonneg_left hR.le)
      apply (le_div_iff₀ hR).mpr
      nlinarith [mul_le_mul_of_nonneg_left hx (hR.le.trans hx)]))
  rw [integral_add' hmin (hi.div_const R₀),integral_div] at ht
  have hh : (∫ x, wallValue ha hb 5 x ^ 2 ∂Pstd) / R₀ ≤ 1/8 * mCircle.real s := by
    apply (div_le_iff₀ hR).mpr
    refine ((wall_second ha hb 5).le.trans (ENNReal.toReal_mono hc (hU hb hb hd hd))).trans ?_
    unfold R₀
    rw [mul_assoc, mul_div_cancel₀ _ hsp.ne']
    linarith
  linarith
end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitPositive -/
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
local instance bCountPalmVisitPositive : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitPositive : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitPositive : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitPositive : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2)) {M : Ω → FiniteMeasure B}
  (hm : Measurable M)
  (hv : CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) M)
include ht hm hv

theorem test_nonzero {g : C(B,ℝ)} (hg : ∀ z, 0 ≤ g z) {s : Set B}
    (hs : MeasurableSet s) (hsp : 0 < mCircle.real s) (h : ∀ z ∈ s, 1 ≤ g z) :
    ∀ᵐ x ∂Pstd, value (M x) g ≠ 0 := by
  have hy : CriticalLength.InProbability Pstd (fun i x => value (scaledChaos (ha i) (hb i) x) g)
      (fun x => value (M x) g) := by
    intro u hu
    obtain ⟨v,hv',hv''⟩ := hv u hu
    exact ⟨v,hv',hv''.mono fun x hx => ((test_cont g).tendsto _).comp hx⟩
  rcases test_zero_one g hg ha hb hy with hz|hz
  · rw [ae_iff];simpa using hz
  have hmg : Measurable (fun x => value (M x) g) := measurable_test _
    (measurable_subtype_coe.comp hm) (BoundedContinuousFunction.mkOfCompact g)
  have he : ∀ᵐ x ∂Pstd, value (M x) g = 0 :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hmg measurable_const)).mpr hz
  obtain ⟨v,hv',hv''⟩ := hy id strictMono_id
  obtain ⟨R₀,hR,hc⟩ := clipped_chance hg hs hsp h
  let f := fun i x => min (clipped (ha (v i)) (hb (v i)) g x) R₀
  have hl : Tendsto (fun i => ∫ x, f i x ∂Pstd) atTop (𝓝 0) := by
    suffices Tendsto (fun i => ∫ x, f i x ∂Pstd) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂Pstd)) by simpa using this
    refine tendsto_integral_of_dominated_convergence (fun _ => R₀)
      (fun i => ((clipped_meas (ha (v i)) (hb (v i)) g).min measurable_const).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro i
      filter_upwards with x
      unfold f
      rw [Real.norm_of_nonneg (le_min (clipped_pos (ha (v i)) (hb (v i)) hg x) hR.le)]
      exact min_le_right _ _
    filter_upwards [he,hv''] with x hx hx'
    change Tendsto (fun i => value (scaledChaos (ha (v i)) (hb (v i)) x) g) atTop (𝓝 (value (M x) g)) at hx'
    rw [hx] at hx'
    exact squeeze_zero (fun i => le_min (clipped_pos _ _ hg x) hR.le)
      (fun i => (min_le_left _ _).trans (min_le_left _ _)) hx'
  have hh : 1/8 * mCircle.real s ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [(ht.comp hv'.tendsto_atTop).eventually
      (le_mem_nhds (by norm_num : (2:ℝ)-1/64 < 2))] with i hi
    exact hc (ha (v i)) (hb (v i)) (by change 2-1/64 ≤ a (v i) at hi;linarith)
  exact absurd hh (not_le.mpr (by positivity))

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitSupport -/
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
local instance bCountPalmVisitSupport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitSupport : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitSupport : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitSupport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
  (ht : Tendsto a atTop (𝓝 2)) {M : Ω → FiniteMeasure B}
  (hm : Measurable M)
  (hv : CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) M)
include ht hm hv

theorem visit_open {U : Set B} (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂Pstd, 0 < (M x : Measure B) U := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hp := half_pos hr
  let g : C(B,ℝ) := ⟨fun y => max 0 (2 - dist y z / (r/2)),by fun_prop⟩
  have hg (y) : 0 ≤ g y := le_max_left _ _
  have hu (y) (hy : y ∈ ball z (r/2)) : 1 ≤ g y := by
    refine le_trans ?_ (le_max_right (0:ℝ) (2 - dist y z / (r/2)))
    linarith [(div_le_one hp).mpr (mem_ball.mp hy).le]
  have ht := test_nonzero ha hb ht hm hv hg isOpen_ball.measurableSet
    (open_length isOpen_ball ⟨z,mem_ball_self hp⟩) hu
  filter_upwards [ht] with x hx
  refine pos_iff_ne_zero.mpr fun h0 => hx ?_
  have hae : ∀ᵐ y ∂(M x : Measure B), y ∉ U := by rw [ae_iff];simpa using h0
  unfold value
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with y hy
  have hd : r ≤ dist y z := le_of_not_gt fun h => hy (hs (mem_ball.mpr h))
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by linarith)))

theorem visit_full_support : ∀ᵐ x ∂Pstd, (M x : Measure B).IsOpenPosMeasure := by
  obtain ⟨b,hbc,hem,hB⟩ := exists_countable_basis B
  have hall : ∀ᵐ x ∂Pstd, ∀ U ∈ b, 0 < (M x : Measure B) U :=
    (ae_ball_iff hbc).mpr fun U hu =>
      visit_open ha hb ht hm hv (hB.isOpen hu) (Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hu))
  filter_upwards [hall] with x hx
  constructor
  rintro U ho ⟨z,hz⟩
  obtain ⟨V,hv,_,hvu⟩ := hB.exists_subset_of_mem_open hz ho
  exact ((hx V hv).trans_le (measure_mono hvu)).ne'

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitFinite -/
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
local instance bCountPalmVisitFinite : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitFinite : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitFinite : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitFinite : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

theorem finite_limit {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2)
    (ht : Tendsto a atTop (𝓝 2)) :
    ∃ M : Ω → FiniteMeasure B, Measurable M ∧
      CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) M ∧
      ∀ᵐ x ∂Pstd, NoAtoms (M x).toMeasure ∧ (M x).toMeasure.IsOpenPosMeasure := by
  have hd := joined_thin hb ht
  obtain ⟨Y,_,hy,_,_⟩ := scalar_gram ha hb ht
    (fun m => gram_from_away ha hb m ht (visit_off m hb ht) (hd m))
  obtain ⟨M,hm,hl,_⟩ := scalar_to_measure ha hb ht hy
  exact ⟨M,hm,hl,(diffuse_gram ha hb hd hl).and (visit_full_support ha hb ht hm hl)⟩

theorem finite_joint {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i < 2)
    (hta : Tendsto a atTop (𝓝 2)) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i < 2)
    (htb : Tendsto b atTop (𝓝 2)) :
    ∃ V : Ω → FiniteMeasure B, CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (ha' i)) V ∧
      CriticalLength.InProbability Pstd (fun i => scaledChaos (hb i) (hb' i)) V := by
  have hp (i) : 0 < weave a b i := by unfold weave;split <;> first | exact ha _ | exact hb _
  have hs (i) : weave a b i < 2 := by unfold weave;split <;> first | exact ha' _ | exact hb' _
  obtain ⟨V,_,h,_⟩ := finite_limit hp hs (weave_limit hta htb)
  have heq {x y : ℝ} (h : x = y) (hx : 0 < x) (hx' : x < 2) (hy : 0 < y) (hy' : y < 2) :
      scaledChaos hx hx' = scaledChaos hy hy' := by subst y;rfl
  refine ⟨V,?_,?_⟩
  · have hh := subseq_prob h (u := fun i => 2*i) (by intro i j hij;dsimp;omega)
    rwa [show (fun j => scaledChaos (hp (2*j)) (hs (2*j))) = (fun j => scaledChaos (ha j) (ha' j)) from
      funext fun j => heq (weave_even a b j) _ _ _ _] at hh
  have hh := subseq_prob h (u := fun i => 2*i+1) (by intro i j hij;dsimp;omega)
  rwa [show (fun j => scaledChaos (hp (2*j+1)) (hs (2*j+1))) = (fun j => scaledChaos (hb j) (hb' j)) from
    funext fun j => heq (weave_odd a b j) _ _ _ _] at hh

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end

/-! ## PalmVisitCircle -/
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
local instance bCountPalmVisitCircle : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmVisitCircle : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmVisitCircle : Nonempty B := ⟨unitMark⟩
local instance probPalmVisitCircle : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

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

def finiteEndpoint (M : Ω → FiniteMeasure B) :=
  Measurable M ∧ (∀ᵐ x ∂Pstd, NoAtoms (M x).toMeasure ∧ (M x).toMeasure.IsOpenPosMeasure) ∧
    ∀ {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 2), Tendsto a atTop (𝓝 2) →
      CriticalLength.InProbability Pstd (fun i => scaledChaos (ha i) (hb i)) M

theorem finite_endpoint : ∃ V, finiteEndpoint V := by
  obtain ⟨V,hv,hh,hp⟩ := finite_limit approach_pos approach_lt approach_limit
  refine ⟨V,hv,hp,?_⟩
  intro a ha hb ht
  obtain ⟨W,hw,h⟩ := finite_joint approach_pos approach_lt approach_limit ha hb ht
  have he := prob_ae_unique hh hw
  intro u hu
  obtain ⟨v,hv',hl⟩ := h u hu
  refine ⟨v,hv',?_⟩
  filter_upwards [he,hl] with x hx hl'
  rwa [hx]

theorem finite_unique {V W : Ω → FiniteMeasure B} (hv : finiteEndpoint V) (hw : finiteEndpoint W) :
    V =ᵐ[Pstd] W := by
  exact prob_ae_unique (hv.2.2 approach_pos approach_lt approach_limit)
    (hw.2.2 approach_pos approach_lt approach_limit)

def criticalCircle : Ω → FiniteMeasure B := finite_endpoint.choose
theorem circle_spec : finiteEndpoint criticalCircle := finite_endpoint.choose_spec

theorem radial_from_circle {V : Ω → Perimeter} (hv : radialEndpoint V) :
    V =ᵐ[Pstd] convertLength ∘ criticalCircle := by
  haveI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  refine prob_ae_unique (hv.2.2 approach_pos approach_lt approach_limit) ?_
  intro u hu
  obtain ⟨v,hv,h⟩ := circle_spec.2.2 approach_pos approach_lt approach_limit u hu
  refine ⟨v,hv,?_⟩
  filter_upwards [h] with x hx
  simpa only [Function.comp_def,convert_scaled] using (convert_cont.tendsto _).comp hx

def criticalRim := convertLength ∘ criticalCircle
theorem rim_spec : radialEndpoint criticalRim := by
  obtain ⟨V,hv⟩ := radial_endpoint
  have he : V =ᵐ[Pstd] criticalRim := radial_from_circle hv
  refine ⟨convert_meas.comp circle_spec.1,?_,?_⟩
  · filter_upwards [he,hv.2.1] with x hx hh
    rwa [← hx]
  intro a ha hb ht u hu
  obtain ⟨v,hv',hl⟩ := hv.2.2 ha hb ht u hu
  refine ⟨v,hv',?_⟩
  filter_upwards [he,hl] with x hx hl'
  rwa [← hx]

end Block

end MarkLimit
end DiskDet.TripleAction.Palm

end
end
