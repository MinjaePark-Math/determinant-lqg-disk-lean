import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # Local-to-global steps for the critical length (Lemma A.1)

The input measures of a patch are already transported to the boundary.
The weights can change with the approximation and the outcome. They account
for the vertical averages and the smooth changes of coordinates. The strip
convergence and coupling with a disk are separate analytic inputs.
-/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
namespace DiskDet.CriticalLength

variable {B I Ω : Type*} [MeasurableSpace B] [TopologicalSpace B]
    [OpensMeasurableSpace B] [Fintype I] [MeasurableSpace Ω]

/-- Weak convergence still permits varying, uniformly convergent test
functions. The masses converge, so no separate mass bound is needed. -/
theorem varying_test {μs : ℕ → FiniteMeasure B} {μ : FiniteMeasure B}
    {fs : ℕ → B →ᵇ ℝ≥0} {f : B →ᵇ ℝ≥0}
    (hm : Tendsto μs atTop (𝓝 μ)) (hf : Tendsto fs atTop (𝓝 f)) :
    Tendsto (fun n => (μs n).testAgainstNN (fs n)) atTop (𝓝 (μ.testAgainstNN f)) := by
  have h := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hm f
  have h₁ := (NNReal.continuous_coe.tendsto _).comp hm.mass
  have h₂ := (h₁.mul (tendsto_iff_dist_tendsto_zero.mp hf)).add
    (tendsto_iff_dist_tendsto_zero.mp h)
  rw [mul_zero, zero_add] at h₂
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => dist_nonneg) (fun n => ?_)
  exact (dist_triangle _ ((μs n).testAgainstNN f) _).trans
    (add_le_add ((μs n).testAgainstNN_lipschitz.dist_le_mul _ _) le_rfl)

/-- Local integral identities tested on the support of each partition
function. No consistency outside those supports is required. -/
def LocallyWeighted (φ : I → B →ᵇ ℝ≥0) (μ : FiniteMeasure B)
    (τs : I → FiniteMeasure B) (g : I → B →ᵇ ℝ≥0) : Prop :=
  ∀ i f, μ.testAgainstNN (φ i * f) = (τs i).testAgainstNN (g i * (φ i * f))

theorem partition_sum {φ : I → B →ᵇ ℝ≥0} (hu : ∑ i, φ i = 1)
    {μ : FiniteMeasure B} {τs : I → FiniteMeasure B} {g : I → B →ᵇ ℝ≥0}
    (h : LocallyWeighted φ μ τs g) (f : B →ᵇ ℝ≥0) :
    μ.testAgainstNN f = ∑ i, (τs i).testAgainstNN (g i * (φ i * f)) := by
  unfold LocallyWeighted at h
  simp_rw [← h]
  change μ.toWeakDualBCNN f = ∑ i, μ.toWeakDualBCNN (φ i * f)
  rw [← map_sum, ← Finset.sum_mul, hu, one_mul]

omit [MeasurableSpace B] [OpensMeasurableSpace B] in
private theorem mul_test {gs : ℕ → B →ᵇ ℝ≥0} {g : B →ᵇ ℝ≥0}
    (hg : Tendsto gs atTop (𝓝 g)) (f : B →ᵇ ℝ≥0) :
    Tendsto (fun n => gs n * f) atTop (𝓝 (g * f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (tendsto_iff_dist_tendsto_zero.mp hg).mul_const (nndist f 0 : ℝ)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun n => ?_)
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro b
  change dist (gs n b * f b) (g b * f b) ≤ _
  rw [NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_mul, ← sub_mul, abs_mul,
    abs_of_nonneg (f b).coe_nonneg, ← NNReal.dist_eq]
  exact mul_le_mul (BoundedContinuousFunction.dist_coe_le_dist b)
    (NNReal.coe_mono (BoundedContinuousFunction.NNReal.upper_bound f b)) (f b).coe_nonneg dist_nonneg

theorem weak_glue {φ : I → B →ᵇ ℝ≥0} (hu : ∑ i, φ i = 1)
    {μs : ℕ → FiniteMeasure B} {μ : FiniteMeasure B}
    {τs : ℕ → I → FiniteMeasure B} {τ₀ : I → FiniteMeasure B}
    {gs : ℕ → I → B →ᵇ ℝ≥0} {g : I → B →ᵇ ℝ≥0}
    (hs : ∀ n, LocallyWeighted φ (μs n) (τs n) (gs n)) (h : LocallyWeighted φ μ τ₀ g)
    (hm : ∀ i, Tendsto (fun n => τs n i) atTop (𝓝 (τ₀ i)))
    (hg : ∀ i, Tendsto (fun n => gs n i) atTop (𝓝 (g i))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp_rw [partition_sum hu (hs _) f, partition_sum hu h f]
  exact tendsto_finset_sum _ fun i _ => varying_test (hm i) (mul_test (hg i) _)

/-- The subsequence characterization of convergence in probability, phrased
without making a choice of metric for the weak topology. -/
def InProbability {X : Type*} [TopologicalSpace X] (P : Measure Ω)
    (xs : ℕ → Ω → X) (x : Ω → X) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u → ∃ v : ℕ → ℕ, StrictMono v ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => xs (u (v n)) ω) atTop (𝓝 (x ω))

theorem inProbability_iff {X : Type*} [MetricSpace X] (P : Measure Ω) [IsFiniteMeasure P]
    {xs : ℕ → Ω → X} {x : Ω → X} (h : ∀ n, AEStronglyMeasurable (xs n) P) :
    InProbability P xs x ↔ TendstoInMeasure P xs atTop x :=
  (exists_seq_tendstoInMeasure_atTop_iff h).symm

omit [Fintype I] in
private theorem simultaneous {X : Type*} [TopologicalSpace X] {P : Measure Ω}
    {xs : ℕ → Ω → I → X} {x : Ω → I → X}
    (h : ∀ i, InProbability P (fun n ω => xs n ω i) (fun ω => x ω i))
    (s : Finset I) (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (fun n => xs (u (v n)) ω i) atTop (𝓝 (x ω i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v, hv, ht⟩ := ih
    obtain ⟨w, hw, he⟩ := h i (u ∘ v) (hu.comp hv)
    refine ⟨v ∘ w, hv.comp hw, ?_⟩
    filter_upwards [ht, he] with ω ho hi
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    exact (ho j hj).comp hw.tendsto_atTop

/-- Weak convergence in probability for the full length, from convergence
in probability of each patch measure and each bounded continuous factor.
The different patches and factors need not be independent. -/
theorem patch_in_probability {φ : I → B →ᵇ ℝ≥0} (hu : ∑ i, φ i = 1)
    {P : Measure Ω} {μs : ℕ → Ω → FiniteMeasure B} {μ : Ω → FiniteMeasure B}
    {τs : ℕ → Ω → I → FiniteMeasure B} {τ₀ : Ω → I → FiniteMeasure B}
    {gs : ℕ → Ω → I → B →ᵇ ℝ≥0} {g : Ω → I → B →ᵇ ℝ≥0}
    (hs : ∀ n, ∀ᵐ ω ∂P, LocallyWeighted φ (μs n ω) (τs n ω) (gs n ω))
    (h : ∀ᵐ ω ∂P, LocallyWeighted φ (μ ω) (τ₀ ω) (g ω))
    (hm : ∀ i, InProbability P (fun n ω => τs n ω i) (fun ω => τ₀ ω i))
    (hg : ∀ i, InProbability P (fun n ω => gs n ω i) (fun ω => g ω i)) :
    InProbability P μs μ := by
  intro u hu'
  obtain ⟨v, hv, hv'⟩ := simultaneous (xs := τs) (x := τ₀) hm Finset.univ u hu'
  obtain ⟨w, hw, hw'⟩ := simultaneous (xs := gs) (x := g) hg Finset.univ (u ∘ v) (hu'.comp hv)
  refine ⟨v ∘ w, hv.comp hw, ?_⟩
  filter_upwards [hv', hw', ae_all_iff.mpr hs, h] with ω hω hgω hsω he
  exact weak_glue (τs := fun n => τs (u (v (w n))) ω) (gs := fun n => gs (u (v (w n))) ω) hu
    (fun _ => hsω _) he (fun i => (hω i (Finset.mem_univ _)).comp hw.tendsto_atTop)
    (fun i => hgω i (Finset.mem_univ _))

/-- A finite cover by patches whose restrictions are positive continuous
reweightings of finite diffuse records gives finiteness and absence of
atoms. Only one of the reference records needs positive mass. -/
theorem patch_properties [MeasurableSingletonClass B] (μ : Measure B) (s : I → Set B)
    (cover : (⋃ i, s i) = Set.univ) (κ : I → Measure B)
    [∀ i, IsFiniteMeasure (κ i)] [∀ i, NoAtoms (κ i)] (hn : ∃ i, κ i ≠ 0)
    (g : I → B →ᵇ ℝ≥0) (hp : ∀ i z, 0 < g i z)
    (he : ∀ i, μ.restrict (s i) = (κ i).withDensity (fun z => (g i z : ℝ≥0∞))) :
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧ NoAtoms μ := by
  refine ⟨⟨?_⟩, ?_, ⟨?_⟩⟩
  · rw [← cover]
    apply lt_of_le_of_lt (measure_iUnion_fintype_le μ s)
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [← Measure.restrict_apply_univ, he i, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono
      (g := fun _ => (nndist (g i) 0 : ℝ≥0∞))
      (fun z => ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound _ _))) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  · obtain ⟨i, hi⟩ := hn
    letI : NeZero (κ i) := ⟨hi⟩
    intro hz
    have hw : (κ i).withDensity (fun z => (g i z : ℝ≥0∞)) = 0 := by
      rw [← he i, hz]
      simp
    obtain ⟨z, hz⟩ := (withDensity_eq_zero
      (show Measurable (fun z => (g i z : ℝ≥0∞)) by fun_prop).aemeasurable hw).exists
    exact (ENNReal.coe_pos.mpr (hp i z)).ne' hz
  · intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show z ∈ ⋃ i, s i by rw [cover]; trivial)
    have h0 := withDensity_absolutelyContinuous (κ i) (fun b => (g i b : ℝ≥0∞))
      (show κ i {z} = 0 from measure_singleton _)
    rw [← he i, Measure.restrict_apply (measurableSet_singleton _),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hi)] at h0
    exact h0

end DiskDet.CriticalLength
