import DiskDet.RadialSecondMoment
import DiskDet.CriticalLength
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import DiskDet.Boundary
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! ## RadialCircleChaos -/
section
/-!
# Radial circle chaos and the three boundary insertions

This module continues DiskDet.RadialSecondMoment in the isolated v3 project.
For a² < 2, the harmonic field defines a random finite Borel measure with
full support and no atoms. Its radial approximants converge weakly in
probability even with a nonnegative integrable deterministic weight.
The three-mark insertion gives finite positive mass. The perimeter bias
is proved to normalize for 1 ≤ a² < 2. In this range we also prove
change of exponent for the biased law and convergence after normalization.

This construction uses normalized arclength and the standard Gaussian
coordinates. It does not identify the measure with semicircle GFF chaos
or assert the law of a quantum disk.
-/

/-! Weak convergence from a countable family on compact metrizable spaces.
We first build the limiting positive linear functional on continuous functions. -/
open MeasureTheory Filter Topology TopologicalSpace CompactlySupported
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.RadialWeak

section Compact
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def value (μ : FiniteMeasure X) (f : C(X, ℝ)) := ∫ x, f x ∂(μ : Measure X)

theorem int_test (μ : FiniteMeasure X) (f : C(X, ℝ)) :
    Integrable (⇑f) (μ : Measure X) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

theorem stability (μ : FiniteMeasure X) (f g : C(X, ℝ)) :
    dist (value μ f) (value μ g) ≤ dist f g * (μ : Measure X).real Set.univ := by
  unfold value
  rw [dist_eq_norm, ← integral_sub (int_test μ f) (int_test μ g)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist x

theorem represent {μ : ℕ → FiniteMeasure X}
    (hc : ∀ f, CauchySeq (fun n => value (μ n) f)) :
    ∃ ρ : FiniteMeasure X, Tendsto μ atTop (𝓝 ρ) := by
  choose L hL using fun f => cauchySeq_tendsto_of_complete (hc f)
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun f => L f.toContinuousMap
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (hL (f + g).toContinuousMap)
      refine ((hL f.toContinuousMap).add (hL g.toContinuousMap)).congr' ?_
      exact Eventually.of_forall fun n =>
        (integral_add (int_test (μ n) f.toContinuousMap) (int_test (μ n) g.toContinuousMap)).symm
    map_smul' := by
      intro c f
      apply tendsto_nhds_unique (hL (c • f).toContinuousMap)
      refine ((hL f.toContinuousMap).const_mul c).congr' ?_
      exact Eventually.of_forall fun n => (integral_const_mul c (⇑f) (μ := (μ n : Measure X))).symm
    monotone' := by
      intro f g h
      exact le_of_tendsto_of_tendsto' (hL f.toContinuousMap) (hL g.toContinuousMap)
        (fun n => integral_mono (int_test (μ n) f.toContinuousMap)
          (int_test (μ n) g.toContinuousMap) (fun x => h x)) }
  refine ⟨⟨RealRMK.rieszMeasure Λ, by unfold RealRMK.rieszMeasure; infer_instance⟩, FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  let g : C_c(X, ℝ) := ⟨f.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  change Tendsto (fun n => value (μ n) f.toContinuousMap) atTop
    (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact hL f.toContinuousMap

def tests (X : Type*) [MetricSpace X] [CompactSpace X] (i : ℕ) : C(X, ℝ) :=
  denseSeq C(X, ℝ) i

theorem weak_exists {μ : ℕ → FiniteMeasure X} {b : ℝ} {y : ℕ → ℝ}
    (hm : Tendsto (fun n => (μ n : Measure X).real Set.univ) atTop (𝓝 b))
    (ht : ∀ i, Tendsto (fun n => value (μ n) (tests X i)) atTop (𝓝 (y i))) :
    ∃ ρ : FiniteMeasure X, Tendsto μ atTop (𝓝 ρ) := by
  apply represent
  intro f
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let K := |b| + 1
  have hk : 0 < K := by unfold K; positivity
  have hd : DenseRange (tests X) := denseRange_denseSeq _
  obtain ⟨j,hj⟩ := hd.exists_dist_lt f (by positivity : 0 < ε / 3 / K)
  have hb := hm.eventually (gt_mem_nhds (show b < K by unfold K; linarith [le_abs_self b]))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  have hnear (n : ℕ) (hn : n ≥ N) : dist (value (μ n) f) (value (μ n) (tests X j)) < ε / 3 :=
    (stability _ _ _).trans_lt ((mul_le_mul_of_nonneg_left (hN n hn).le dist_nonneg).trans_lt
      ((lt_div_iff₀ hk).mp hj))
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp (ht j).cauchySeq (ε / 3) (by positivity)
  refine ⟨max N M, fun m hm' n hn' => ?_⟩
  have hm1 := hnear m (le_trans (le_max_left _ _) hm')
  have hn1 := hnear n (le_trans (le_max_left _ _) hn')
  rw [dist_comm] at hn1
  have hmn := hM m (le_trans (le_max_right _ _) hm') n (le_trans (le_max_right _ _) hn')
  exact (dist_triangle4 _ (value (μ m) (tests X j)) (value (μ n) (tests X j)) _).trans_lt
    (by linarith)

theorem unique_tests {ρ σ : FiniteMeasure X}
    (he : ∀ i, value ρ (tests X i) = value σ (tests X i)) : ρ = σ := by
  have hc (μ : FiniteMeasure X) : Continuous (value μ) := by
    refine (LipschitzWith.of_dist_le_mul (K := μ.mass) ?_).continuous
    intro f g
    simpa [mul_comm, FiniteMeasure.mass, Measure.real] using stability μ f g
  have h := Continuous.ext_on (s := Set.range (tests X)) (denseRange_denseSeq C(X, ℝ)) (hc ρ) (hc σ)
    (by rintro _ ⟨i,rfl⟩; exact he i)
  apply FiniteMeasure.ext_of_forall_integral_eq
  exact fun f => congrFun h f.toContinuousMap

end Compact

/-- A single deterministic subsequence for all countably many tests. -/
theorem simultaneous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : ℕ → ℕ → Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure P (F i) atTop (Y i)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ x ∂P, ∀ i, Tendsto (fun n => F i (u n) x) atTop (𝓝 (Y i x)) := by
  let δ := fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n
  have hp (n) : 0 < δ n := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp)))
  have hz : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hev (n : ℕ) : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (n+1),
      P {x | δ n ≤ edist (F i k x) (Y i x)} < δ n :=
    (eventually_all_finset _).mpr fun i _ => (h i _ (hp n)).eventually (gt_mem_nhds (hp n))
  obtain ⟨u,hu,hub⟩ := extraction_forall_of_eventually hev
  refine ⟨u,hu,ae_all_iff.mpr ?_⟩
  intro i
  let bad := fun n => {x | i ≤ n ∧ δ n ≤ edist (F i (u n) x) (Y i x)}
  have hb (n) : P (bad n) ≤ δ n := by
    by_cases hi : i ≤ n
    · exact (measure_mono (fun _ hx => hx.2)).trans
        (hub n i (Finset.mem_range.mpr (by omega))).le
    · simp [bad,hi]
  have hsum : (∑' n, P (bad n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    simpa only [δ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using (ENNReal.ofNat_ne_top (n := 2))
  filter_upwards [ae_eventually_notMem hsum] with x hx
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx, eventually_ge_atTop i, hz.eventually (gt_mem_nhds hε)] with n hn hi he
  exact lt_trans (lt_of_not_ge (fun hle => hn ⟨hi, hle⟩)) he

end DiskDet.RadialWeak
end

/-! Construction of the weak radial chaos limit on the unit circle
in the range a² < 2. The same harmonic series is used for all radii. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding HarmonicMass RadialPairMoment RadialWeak
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
set_option maxHeartbeats 450000

local instance circleCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

local instance circleCountable : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-- Remove a single measurable null set for all radii and all points. -/
def exceptional := toMeasurable Pstd {x : Ω | ¬ Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)}

theorem regular_ae : ∀ᵐ x ∂Pstd, x ∉ exceptional := by
  rw [ae_iff]
  simp only [not_not, Set.setOf_mem_eq, exceptional, measure_toMeasurable]
  exact ae_iff.mp weighted_ae

open Classical in
def radial (r : ℝ) (x : Ω) (z : B) : ℝ :=
  if x ∈ exceptional then 0 else
    Readout.field id (fun j => mode j (r * z.val)) x

theorem radial_measurable (r : ℝ) : Measurable (Function.uncurry (radial r)) := by
  classical
  have hm : Measurable (fun p : Ω × B =>
      Readout.field id (fun j => mode j (r * p.2.val)) p.1) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro n
    apply Continuous.stronglyMeasurable
    apply continuous_finset_sum
    intro j _
    exact (continuous_apply j |>.comp continuous_fst).smul
      ((continuous_mode j).comp (by fun_prop : Continuous (fun p : Ω × B => (r : ℂ) * p.2.val)))
  exact Measurable.ite (measurable_fst (measurableSet_toMeasurable _ _)) measurable_const hm

variable {r a : ℝ}
theorem radial_eq {x : Ω} (hx : x ∉ exceptional) (hr : r ∈ I) (z : B) :
    radial r x z = field x (r * z.val) := by
  have hw : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2) :=
    by_contra fun h => hx (subset_toMeasurable _ _ h)
  rw [radial, if_neg hx]
  exact ((field_locally hw).hasSum
    (mem_ball_zero_iff.mpr ((radial_norm hr.1 z).trans_lt hr.2))).tendsto_sum_nat.limUnder_eq

theorem radial_continuous (hr : r ∈ I) (x : Ω) : Continuous (radial r x) := by
  by_cases hx : x ∈ exceptional
  · simpa only [show radial r x = fun _ => 0 by funext z; simp [radial, hx]]
      using (continuous_const : Continuous (fun _ : B => (0 : ℝ)))
  have hw : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2) :=
    by_contra fun h => hx (subset_toMeasurable _ _ h)
  have hc : ContinuousOn (field x) (Metric.ball 0 1) := by
    apply (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (field_locally hw)).continuousOn
    filter_upwards with s
    exact (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_mode j)).continuousOn
  rw [show radial r x = fun z => field x (r * z.val) from funext (radial_eq hx hr)]
  exact hc.comp_continuous (by fun_prop : Continuous (fun z : B => (r : ℂ) * z.val))
    (fun z => mem_ball_zero_iff.mpr ((radial_norm hr.1 z).trans_lt hr.2))

def time (r : ℝ) := -Real.log (1-r^2)
def W (a r : ℝ) (x : Ω) (z : B) := weight a (time r) (radial r x z)

theorem W_continuous (a : ℝ) (hr : r ∈ I) (x : Ω) : Continuous (W a r x) := by
  have h := radial_continuous hr x
  unfold W weight
  fun_prop

theorem W_pos (a r : ℝ) (x : Ω) (z : B) : 0 < W a r x z := Real.exp_pos _

def cutoff (a : ℝ) (r : ℝ) (hr : r ∈ I) (x : Ω) : FiniteMeasure B :=
  ⟨mCircle.withDensity (fun z => ENNReal.ofReal (W a r x z)),
    isFiniteMeasure_withDensity_ofReal
      ((BoundedContinuousFunction.mkOfCompact ⟨W a r x, W_continuous a hr x⟩).integrable _).hasFiniteIntegral⟩

def base (g : C(B, ℝ)) := mCircle.withDensity fun z => ENNReal.ofReal (g z)

instance base_finite (g : C(B, ℝ)) : IsFiniteMeasure (base g) :=
  isFiniteMeasure_withDensity_ofReal ((BoundedContinuousFunction.mkOfCompact g).integrable _).hasFiniteIntegral

instance base_diffuse (g : C(B, ℝ)) : NoAtoms (base g) :=
  ⟨fun z => withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩

theorem energy (ha : a^2 < 2) (g : C(B, ℝ)) :
    Integrable (kernel a 1) ((base g).prod (base g)) := by
  unfold base
  rw [prod_withDensity g.continuous.measurable.ennreal_ofReal g.continuous.measurable.ennreal_ofReal]
  let f := fun p : B × B => (g p.1).toNNReal * (g p.2).toNNReal
  have hf : Continuous f := by unfold f; fun_prop
  have he : (fun p : B × B => ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)) =
      fun p => (f p : ℝ≥0∞) := by funext p; simp [f, ENNReal.ofReal]
  rw [he, integrable_withDensity_iff_integrable_smul hf.measurable]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hc : Continuous (fun p => (f p : ℝ)) := by fun_prop
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (circle_energy ha).bdd_mul hc.measurable.aestronglyMeasurable ⟨K,fun p => hK p trivial⟩

variable (ha : a^2 < 2)

theorem pair_cutoff (g : C(B, ℝ)) (hg : ∀ z, 0 ≤ g z) (hr : r ∈ I) {x : Ω}
    (hx : x ∉ exceptional) :
    value (cutoff a r hr x) g = mass (base g) a r x := by
  unfold value cutoff mass base
  change (∫ z, g z ∂mCircle.withDensity (fun z => ENNReal.ofReal (W a r x z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (W_continuous a hr x).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (W_pos _ _ _ _).le, ENNReal.toReal_ofReal (hg z),
    smul_eq_mul, smul_eq_mul, mul_comm]
  simp [W, time, radial, hx, approx]

def test : ℕ → C(B, ℝ)
  | 0 => 1
  | n+1 => tests B n + ContinuousMap.const B ‖tests B n‖

theorem test_nonneg (j : ℕ) (z : B) : 0 ≤ test j z := by
  cases j with
  | zero => exact zero_le_one
  | succ i =>
    simp only [test, ContinuousMap.add_apply, ContinuousMap.const_apply]
    have h := (tests B i).norm_coe_le_norm z
    rw [Real.norm_eq_abs, abs_le] at h
    linarith [h.1]

def testLimit (i : ℕ) := (exists_common_limit _ (energy ha (test i))).choose

theorem test_in_measure (i : ℕ) (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I)
    (hl : Tendsto v atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun n x => value (cutoff a (v n) (hv n) x) (test i)) atTop
      (testLimit ha i) := by
  have h := (exists_common_limit _ (energy ha (test i))).choose_spec v hv hl
  refine (tendstoInMeasure_of_tendsto_Lp h).congr ?_ (EventuallyEq.rfl)
  intro n
  refine (mem_two _ (energy ha (test i)) (hv n)).coeFn_toLp.trans ?_
  filter_upwards [regular_ae] with x hx
  exact (pair_cutoff (test i) (test_nonneg i) (hv n) hx).symm

theorem value_zero (μ : FiniteMeasure B) :
    value μ (test 0) = (μ : Measure B).real Set.univ := by
  simp [value, test, integral_const]

theorem value_shift (μ : FiniteMeasure B) (j : ℕ) :
    value μ (tests B j) = value μ (test (j+1)) - ‖tests B j‖ * value μ (test 0) := by
  rw [value_zero, test]
  unfold value
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  rw [integral_add (int_test _ _) (integrable_const _), integral_const, smul_eq_mul, mul_comm]
  ring

def samples (x : Ω) (j : ℕ) := testLimit ha (j+1) x - ‖tests B j‖ * testLimit ha 0 x

theorem realized {x : Ω} {μ : ℕ → FiniteMeasure B}
    (ht : ∀ j, Tendsto (fun n => value (μ n) (test j)) atTop (𝓝 (testLimit ha j x))) :
    ∃ ρ : FiniteMeasure B, Tendsto μ atTop (𝓝 ρ) ∧
      ∀ j, value ρ (tests B j) = samples ha x j := by
  have hm := ht 0
  simp_rw [value_zero] at hm
  have h (j : ℕ) : Tendsto (fun n => value (μ n) (tests B j)) atTop (𝓝 (samples ha x j)) := by
    simp_rw [fun n => value_shift (μ n) j]
    exact (ht (j+1)).sub ((ht 0).const_mul _)
  obtain ⟨ρ,hρ⟩ := weak_exists hm h
  refine ⟨ρ,hρ,fun j => ?_⟩
  exact tendsto_nhds_unique (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ
    (BoundedContinuousFunction.mkOfCompact (tests B j))) (h j)

open Classical in
def chaos (x : Ω) : FiniteMeasure B :=
  if h : ∃ ρ : FiniteMeasure B, ∀ j, value ρ (tests B j) = samples ha x j then
    h.choose else 0

theorem identify {x : Ω} {μ : ℕ → FiniteMeasure B}
    (ht : ∀ j, Tendsto (fun n => value (μ n) (test j)) atTop (𝓝 (testLimit ha j x))) :
    Tendsto μ atTop (𝓝 (chaos ha x)) := by
  obtain ⟨ρ,hρ,he⟩ := realized ha ht
  have hw : ∃ ν : FiniteMeasure B, ∀ j, value ν (tests B j) = samples ha x j := ⟨ρ,he⟩
  have hu : hw.choose = ρ := unique_tests fun j => (hw.choose_spec j).trans (he j).symm
  rw [chaos, dif_pos hw, hu]
  exact hρ

theorem weak_subsequence (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I)
    (hl : Tendsto v atTop (𝓝 1)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ x ∂Pstd,
      Tendsto (fun n => cutoff a (v (u n)) (hv (u n)) x) atTop (𝓝 (chaos ha x)) := by
  obtain ⟨u,hu,he⟩ := simultaneous (fun i => test_in_measure ha i v hv hl)
  exact ⟨u,hu,he.mono (fun _ hx => identify ha hx)⟩

theorem weak_in_probability (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I)
    (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd (fun n => cutoff a (v n) (hv n)) (chaos ha) :=
  fun u hu => weak_subsequence ha (v ∘ u) (fun n => hv (u n)) (hl.comp hu.tendsto_atTop)


theorem measurable_cutoff (a : ℝ) (hr : r ∈ I) : Measurable (cutoff a r hr) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun x => (mCircle.withDensity (fun z => ENNReal.ofReal (W a r x z))) s)
  simp_rw [withDensity_apply _ hs]
  apply Measurable.lintegral_prod_right
  have h := radial_measurable r
  unfold W weight
  exact ((measurable_const.mul h).sub measurable_const).exp.ennreal_ofReal

/-- From a sequence converging almost surely in the weak topology, obtain a
version measurable for the evaluation sigma algebra on finite measures. -/
theorem measurable_version {ν : ℕ → Ω → FiniteMeasure B} {ρ : Ω → FiniteMeasure B}
    (hm : ∀ n, Measurable (ν n))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun n => ν n x) atTop (𝓝 (ρ x))) :
    ∃ C : Ω → FiniteMeasure B, Measurable C ∧ C =ᵐ[Pstd] ρ := by
  classical
  let S := toMeasurable Pstd {x | ¬ Tendsto (fun n => ν n x) atTop (𝓝 (ρ x))}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hz : Pstd S = 0 := (measure_toMeasurable _).trans (ae_iff.mp hl)
  let C := fun x => if x ∈ S then (0 : FiniteMeasure B) else ρ x
  refine ⟨C, ?_, (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx => if_neg hx⟩
  have hm' (n) : Measurable (fun x => ((ν n x) : Measure B)) :=
    measurable_subtype_coe.comp (hm n)
  have ht (f : B →ᵇ ℝ≥0) :
      Measurable (fun x => ∫⁻ z, (f z : ℝ≥0∞) ∂(C x : Measure B)) := by
    let A := fun n x => if x ∈ S then (0 : ℝ≥0∞)
      else ∫⁻ z, (f z : ℝ≥0∞) ∂(ν n x : Measure B)
    apply measurable_of_tendsto_metrizable (f := A)
    · intro n
      exact Measurable.ite hs measurable_const
        ((Measure.measurable_lintegral f.measurable_coe_ennreal_comp).comp (hm' n))
    · apply tendsto_pi_nhds.mpr
      intro x
      by_cases hx : x ∈ S
      · simp [A,C,hx]
      have h : Tendsto (fun n => ν n x) atTop (𝓝 (ρ x)) :=
        by_contra fun h => hx (subset_toMeasurable _ _ h)
      simpa only [A,C,if_neg hx] using
        FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h f
  have hc (s : Set B) (hs : IsClosed s) : Measurable (fun x => (C x : Measure B) s) :=
    measurable_of_tendsto_metrizable (fun n => ht (hs.apprSeq n))
      (tendsto_pi_nhds.mpr fun x =>
        HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (C x : Measure B))
  have hcoe : Measurable (fun x => (C x : Measure B)) :=
    Measurable.measure_of_isPiSystem
      ((BorelSpace.measurable_eq (α := B)).trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hc (hc _ isClosed_univ)
  exact hcoe.subtype_mk

theorem version_exists : ∃ C : Ω → FiniteMeasure B, Measurable C ∧ C =ᵐ[Pstd] chaos ha := by
  obtain ⟨u, hu, h⟩ := radii_exist
  obtain ⟨k,_,hk⟩ := weak_subsequence ha u hu h
  exact measurable_version (ν := fun n => cutoff a (u (k n)) (hu (k n)))
    (fun n => measurable_cutoff _ _) hk

def limit := (version_exists ha).choose

theorem measurable_limit : Measurable (limit ha) := (version_exists ha).choose_spec.1

theorem converges (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd (fun n => cutoff a (v n) (hv n)) (limit ha) := by
  intro u hu
  obtain ⟨k,hk,he⟩ := weak_in_probability ha v hv hl u hu
  refine ⟨k,hk,?_⟩
  filter_upwards [he, (version_exists ha).choose_spec.2] with x hx h
  change limit ha x = chaos ha x at h
  rw [h]
  exact hx


/-- Positive normalized arclength of every nonempty open set, including
neighborhoods of the point where the angular chart wraps around. -/
theorem open_length {U : Set B} (ho : IsOpen U) (hne : U.Nonempty) :
    0 < mCircle.real U := by
  obtain ⟨z,hz⟩ := hne
  have he : point z.val.arg = z := by
    apply Subtype.ext
    simpa [point,z.property] using Complex.norm_mul_exp_arg_mul_I z.val
  have hc : Continuous point := by unfold point; fun_prop
  have hin : z.val.arg ∈ point ⁻¹' U := by simpa [Set.mem_preimage, he]
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp (ho.preimage hc) z.val.arg hin
  let b := max (-Real.pi) (z.val.arg - δ)
  have hb : b < z.val.arg := max_lt (Complex.neg_pi_lt_arg _) (sub_lt_self _ hδ)
  have hsub : Set.Ioc b z.val.arg ⊆ (point ⁻¹' U) ∩ Set.Ioc (-Real.pi) Real.pi := by
    intro t ht
    have ht' := lt_of_le_of_lt (le_max_right _ _) ht.1
    refine ⟨hd ?_, (le_max_left _ _).trans_lt ht.1, ht.2.trans (Complex.arg_le_pi _)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  have hp : 0 < arc U := by
    rw [arc, Measure.map_apply measurable_point ho.measurableSet,
      Measure.restrict_apply' measurableSet_Ioc]
    apply lt_of_lt_of_le _ (measure_mono hsub)
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hb
  apply ENNReal.toReal_pos _ (measure_ne_top mCircle U)
  rw [mCircle, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hp.ne'

theorem cutoff_apply (a : ℝ) (hr : r ∈ I) (s : Set B) (hs : MeasurableSet s)
    {x : Ω} (hx : x ∉ exceptional) :
    (cutoff a r hr x : Measure B) s = ENNReal.ofReal (mass (mCircle.restrict s) a r x) := by
  change (mCircle.withDensity (fun z => ENNReal.ofReal (W a r x z))) s = _
  have hi : Integrable (W a r x) mCircle :=
    (BoundedContinuousFunction.mkOfCompact ⟨_,W_continuous a hr x⟩).integrable _
  rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ (fun z => (W_pos _ _ _ z).le))]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => by simp [W, time, radial, hx, approx])

/-- A fixed closed set retains at least its mean-square limiting mass. -/
theorem closed_lower (s : Set B) (hs : IsClosed s) :
    ∀ᵐ x ∂Pstd, ENNReal.ofReal (setMass ha s x) ≤ (limit ha x : Measure B) s := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  obtain ⟨v,hv,he⟩ := converges ha u hu lu id strictMono_id
  have h := (set_limit ha s).choose_spec.2.2 (u ∘ v) (fun n => hu (v n)) (lu.comp hv.tendsto_atTop)
  obtain ⟨w,hw,hw'⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [regular_ae,he,hw',ae_all_iff.mpr fun n =>
    (mem_two _ (restricted_energy ha s) (hu n)).coeFn_toLp] with x hx hl ht heq
  have hm : Tendsto (fun n => mass (mCircle.restrict s) a (u (v (w n))) x) atTop
      (𝓝 (setMass ha s x)) :=
    ht.congr' (Eventually.of_forall fun n => heq (v (w n)))
  have hwk : Tendsto (fun n => cutoff a (u (v (w n))) (hu (v (w n))) x) atTop (𝓝 (limit ha x)) :=
    hl.comp hw.tendsto_atTop
  have H := FiniteMeasure.limsup_measure_closed_le_of_tendsto hwk hs
  simp_rw [fun n => cutoff_apply a (hu (v (w n))) s hs.measurableSet hx] at H
  exact (ENNReal.tendsto_ofReal hm).limsup_eq.ge.trans H

theorem positive_open {U : Set B} (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂Pstd, 0 < (limit ha x : Measure B) U := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hp : 0 < mCircle.real (Metric.closedBall z δ) :=
    (open_length Metric.isOpen_ball ⟨z,Metric.mem_ball_self hδ⟩).trans_le
      (measureReal_mono Metric.ball_subset_closedBall)
  filter_upwards [closed_lower ha _ Metric.isClosed_closedBall, setMass_positive ha _ hp] with x hx h
  exact (ENNReal.ofReal_pos.mpr h).trans_le (hx.trans (measure_mono hd))

theorem full_support : ∀ᵐ x ∂Pstd, (limit ha x : Measure B).IsOpenPosMeasure := by
  obtain ⟨b,hb,hem,hB⟩ := exists_countable_basis B
  have hall : ∀ᵐ x ∂Pstd, ∀ U ∈ b, 0 < (limit ha x : Measure B) U :=
    (ae_ball_iff hb).mpr fun U hu =>
      positive_open ha (hB.isOpen hu) (Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hu))
  filter_upwards [hall] with x hx
  constructor
  rintro U ho ⟨z,hz⟩
  obtain ⟨V,hv,_,hvu⟩ := hB.exists_subset_of_mem_open hz ho
  exact ((hx V hv).trans_le (measure_mono hvu)).ne'


theorem time_tendsto {v : ℕ → ℝ} (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => time (v n)) atTop atTop := by
  have h : Tendsto (fun n => 1 - (v n)^2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hl.pow 2), ?_⟩
    filter_upwards with n
    exact show 0 < 1 - (v n)^2 by nlinarith [(hv n).1,(hv n).2]
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)

include ha in
/-- The exact project predicate used by the single-mark obstruction.
The second-moment range is insufficient for the full obstruction theorem. -/
theorem support_chaos : FullSupportChaos Pstd mCircle radial a := by
  let v := fun n : ℕ => 1 - 1 / (((n+1 : ℕ) : ℝ) + 1)
  have hvp (n : ℕ) : 0 < v n := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by simp; positivity))
  have hv (n : ℕ) : v n ∈ I :=
    ⟨(hvp n).le, sub_lt_self _ (by positivity)⟩
  have hl : Tendsto v atTop (𝓝 1) := by
    simpa [v,Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k,hk,h⟩ := converges ha v hv hl id strictMono_id
  refine ⟨fun n => time (v (k n)), v ∘ k, fun n => cutoff a (v (k n)) (hv (k n)),
    limit ha, (time_tendsto hv hl).comp hk.tendsto_atTop, ?_, fun _ _ => rfl, h, full_support ha⟩
  intro n
  have hp : 0 < 1 - (v (k n))^2 := by nlinarith [(hvp (k n)),(hv (k n)).2]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith [sq_nonneg (v (k n))])),
    hvp _,(hv _).2,?_⟩
  simp [time,Real.exp_log hp]


theorem mass_nonneg (s : Set B) : ∀ᵐ x ∂Pstd, 0 ≤ setMass ha s x := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  have hl := (set_limit ha s).choose_spec.2.2 u hu lu
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hk, ae_all_iff.mpr fun n =>
    (mem_two _ (restricted_energy ha s) (hu n)).coeFn_toLp] with x hx he
  apply ge_of_tendsto' hx
  intro n
  change 0 ≤ (mem_two _ (restricted_energy ha s) (hu (k n))).toLp _ x
  rw [he (k n)]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem total_mass :
    ∀ᵐ x ∂Pstd, (limit ha x : Measure B).real Set.univ = setMass ha Set.univ x := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  obtain ⟨v,hv,he⟩ := converges ha u hu lu id strictMono_id
  have h := (set_limit ha Set.univ).choose_spec.2.2 (u ∘ v) (fun n => hu (v n))
    (lu.comp hv.tendsto_atTop)
  obtain ⟨w,hw,hw'⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [regular_ae,he,hw',ae_all_iff.mpr fun n =>
    (mem_two _ (restricted_energy ha Set.univ) (hu n)).coeFn_toLp] with x hx hl ht heq
  have hm : Tendsto (fun n => mass (mCircle.restrict Set.univ) a (u (v (w n))) x) atTop
      (𝓝 (setMass ha Set.univ x)) :=
    ht.congr' (Eventually.of_forall fun n => heq (v (w n)))
  have hwk : Tendsto (fun n => cutoff a (u (v (w n))) (hu (v (w n))) x) atTop (𝓝 (limit ha x)) :=
    hl.comp hw.tendsto_atTop
  have hval : Tendsto (fun n => value (cutoff a (u (v (w n))) (hu (v (w n))) x) (test 0))
      atTop (𝓝 (value (limit ha x) (test 0))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hwk
      (BoundedContinuousFunction.mkOfCompact (test 0))
  rw [value_zero] at hval
  apply tendsto_nhds_unique hval
  refine hm.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [value_zero, Measure.real, cutoff_apply a _ _ MeasurableSet.univ hx,
    ENNReal.toReal_ofReal (show 0 ≤ mass (mCircle.restrict Set.univ) a (u (v (w n))) x from
      integral_nonneg (fun _ => (Real.exp_pos _).le))]

theorem mass_split {s t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    ∀ᵐ x ∂Pstd, setMass ha s x = setMass ha t x + setMass ha (s \ t) x := by
  have he : setMass ha s = setMass ha t + setMass ha (s \ t) :=
    (congrArg (setMass ha) (Set.union_diff_cancel h)).symm.trans
      (setMass_union ha Set.disjoint_sdiff_right (hs.diff ht))
  rw [he]
  exact Lp.coeFn_add _ _

theorem borel_lower (s : Set B) (hs : MeasurableSet s) :
    ∀ᵐ x ∂Pstd, setMass ha s x ≤ (limit ha x : Measure B).real s := by
  let d := fun x => max (setMass ha s x - (limit ha x : Measure B).real s) 0
  have hm : Measurable (fun x => (limit ha x : Measure B).real s) :=
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_limit ha))).ennreal_toReal
  have hd : Measurable d :=
    (((Lp.stronglyMeasurable (setMass ha s)).measurable.sub hm).max measurable_const)
  have hi : Integrable d Pstd := by
    apply ((Lp.memLp (setMass ha s)).integrable (by norm_num)).mono' hd.aestronglyMeasurable
    filter_upwards [mass_nonneg ha s] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ d x from le_max_right _ _)]
    exact max_le (sub_le_self _ measureReal_nonneg) hx
  have hn (x) : 0 ≤ d x := le_max_right _ _
  have hz : (∫ x, d x ∂Pstd) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    by_contra! hpos
    obtain ⟨F,hF,hc,hlt⟩ := hs.exists_isClosed_diff_lt (measure_ne_top mCircle s)
      (ENNReal.ofReal_pos.mpr hpos).ne'
    have he : (∫ x, setMass ha (s \ F) x ∂Pstd) = mCircle.real (s \ F) :=
      (set_limit ha (s \ F)).choose_spec.1
    have hu : (∫ x, d x ∂Pstd) ≤ (∫ x, setMass ha (s \ F) x ∂Pstd) := by
      apply integral_mono_ae hi ((Lp.memLp _).integrable (by norm_num))
      filter_upwards [mass_split ha hs hc.measurableSet hF, closed_lower ha F hc,
        mass_nonneg ha (s \ F)] with x hx hlow hnn
      have hle : setMass ha F x ≤ (limit ha x : Measure B).real s :=
        ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlow).trans (measureReal_mono hF)
      exact max_le (by linarith) hnn
    rw [he] at hu
    exact (ENNReal.toReal_lt_of_lt_ofReal hlt).not_ge hu
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (show d x ≤ 0 from hx.le))

/-- On every fixed Borel set, the random measure realizes the L² set mass. -/
theorem evaluation (s : Set B) (hs : MeasurableSet s) :
    (fun x => (limit ha x : Measure B).real s) =ᵐ[Pstd] ⇑(setMass ha s) := by
  filter_upwards [total_mass ha, borel_lower ha s hs, borel_lower ha sᶜ hs.compl,
    mass_split ha MeasurableSet.univ hs (Set.subset_univ _)] with x ht hl hc hd
  rw [measureReal_compl hs] at hc
  rw [Set.compl_eq_univ_diff] at hc
  linarith

end DiskDet.RadialMeasure
end

/-! The second moment measure of the limiting chaos. Its diagonal mass
vanishes, excluding random atoms as well as atoms at deterministic points. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)

section Polarization
variable {X : Type*} [MeasurableSpace X]

def symmetric (μ : Measure (X × X)) := ∀ s t : Set X, MeasurableSet s → MeasurableSet t →
    μ.real (s ×ˢ t) = μ.real (t ×ˢ s)

private theorem add_left (μ : Measure (X × X)) [IsFiniteMeasure μ]
    {s t u : Set X} (hd : Disjoint s t) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    μ.real ((s ∪ t) ×ˢ u) = μ.real (s ×ˢ u) + μ.real (t ×ˢ u) := by
  rw [Set.union_prod]
  exact measureReal_union (Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hd hs.1 ht.1)
    (ht.prod hu)

private theorem polar (μ : Measure (X × X)) [IsFiniteMeasure μ] (h : symmetric μ)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
    μ.real ((s ∪ t) ×ˢ (s ∪ t)) =
      μ.real (s ×ˢ s) + μ.real (t ×ˢ t) + 2 * μ.real (s ×ˢ t) := by
  rw [add_left μ hd ht (hs.union ht), h _ _ hs (hs.union ht), h _ _ ht (hs.union ht),
    add_left μ hd ht hs, add_left μ hd ht ht, h _ _ ht hs]
  ring

/-- A symmetric finite measure is determined by its values on measurable squares. -/
theorem square_ext {μ ν : Measure (X × X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : symmetric μ) (hν : symmetric ν)
    (he : ∀ s : Set X, MeasurableSet s → μ (s ×ˢ s) = ν (s ×ˢ s)) : μ = ν := by
  have hsquare (s : Set X) (hs : MeasurableSet s) : μ.real (s ×ˢ s) = ν.real (s ×ˢ s) :=
    congrArg ENNReal.toReal (he s hs)
  have hf {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) :
      μ.real (s ×ˢ t) = ν.real (s ×ˢ t) := by
    have e := hsquare _ (hs.union ht)
    rw [polar μ hμ hs ht hd, polar ν hν hs ht hd, hsquare s hs, hsquare t ht] at e
    linarith
  apply Measure.ext_prod
  intro s t hs ht
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (s ×ˢ t) = ν.real (s ×ˢ t)
  have e (M : Measure (X × X)) [IsFiniteMeasure M] (h : symmetric M) :
      M.real (s ×ˢ t) = M.real ((s \ t) ×ˢ t) +
        (M.real ((t \ s) ×ˢ (t ∩ s)) + M.real ((t ∩ s) ×ˢ (t ∩ s))) := by
    have e1 := add_left M (Set.disjoint_sdiff_inter (s := s) (t := t)) (hs.inter ht) ht
    have e2 := add_left M (Set.disjoint_sdiff_inter (s := t) (t := s)) (ht.inter hs) (ht.inter hs)
    rw [Set.diff_union_inter, h _ _ (hs.inter ht) ht, Set.inter_comm s t] at e1
    rw [Set.diff_union_inter] at e2
    rw [e1,e2]
  rw [e μ hμ, e ν hν, hf (hs.diff ht) ht Set.disjoint_sdiff_left,
    hf (ht.diff hs) (ht.inter hs) Set.disjoint_sdiff_inter, hsquare _ (ht.inter hs)]

end Polarization

variable {a : ℝ} (ha : a^2 < 2)

def square (x : Ω) : Measure (B × B) :=
  (limit ha x : Measure B).prod (limit ha x : Measure B)

instance square_finite (x : Ω) : IsFiniteMeasure (square ha x) := by unfold square; infer_instance

theorem measurable_square : Measurable (square ha) := by
  have hm (s : Set B) (hs : MeasurableSet s) :
      Measurable fun x => (limit ha x : Measure B) s :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_limit ha))
  have hp (s t : Set B) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      Measurable fun x => square ha x (s ×ˢ t) := by
    simp_rw [square, Measure.prod_prod]
    exact (hm s hs).mul (hm t ht)
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    exact hp _ _ hs ht
  · simpa using hp _ _ MeasurableSet.univ MeasurableSet.univ

def moment := (Pstd).bind (square ha)

def riesz (a : ℝ) := (mCircle.prod mCircle).withDensity fun p => ENNReal.ofReal (kernel a 1 p)

theorem moment_square (s : Set B) (hs : MeasurableSet s) :
    moment ha (s ×ˢ s) = riesz a (s ×ˢ s) := by
  rw [moment, Measure.bind_apply (hs.prod hs) (measurable_square ha).aemeasurable, riesz,
    withDensity_apply _ (hs.prod hs), ← ofReal_integral_eq_lintegral_ofReal (circle_energy ha).restrict
      (ae_of_all _ fun p => (Real.exp_pos _).le), ← setMass_norm ha, ← sq_integral,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp (setMass ha s)).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [evaluation ha s hs] with x hx
  rw [square, Measure.prod_prod, ← hx, ENNReal.ofReal_pow measureReal_nonneg,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), sq]


include ha in
theorem riesz_finite : IsFiniteMeasure (riesz a) :=
  isFiniteMeasure_withDensity_ofReal (circle_energy ha).hasFiniteIntegral

instance moment_finite : IsFiniteMeasure (moment ha) := by
  haveI := riesz_finite ha
  constructor
  simpa using (moment_square ha Set.univ MeasurableSet.univ).trans_lt (measure_lt_top _ _)

theorem moment_symmetric : symmetric (moment ha) := by
  intro s t hs ht
  unfold Measure.real moment
  rw [Measure.bind_apply (hs.prod ht) (measurable_square ha).aemeasurable,
    Measure.bind_apply (ht.prod hs) (measurable_square ha).aemeasurable]
  simp only [square, Measure.prod_prod, mul_comm]

theorem riesz_symmetric (a : ℝ) : symmetric (riesz a) := by
  intro s t hs ht
  unfold Measure.real riesz
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ (ht.prod hs)]
  congr 1
  have hm := setLIntegral_map (μ := mCircle.prod mCircle) (hs.prod ht)
    (measurable_kernel a 1).ennreal_ofReal measurable_swap
  rw [Measure.prod_swap] at hm
  rw [hm]
  have he : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext p; exact and_comm
  rw [he]
  apply lintegral_congr_ae
  filter_upwards with p
  simp [kernel, norm_sub_rev p.1.val p.2.val]

/-- The entire expected product measure, without requiring the two
sets to coincide or to be disjoint. -/
theorem second_moment : moment ha = riesz a := by
  haveI := riesz_finite ha
  exact square_ext (moment_symmetric ha) (riesz_symmetric a) (moment_square ha)

theorem atomless : ∀ᵐ x ∂Pstd, NoAtoms (limit ha x : Measure B) := by
  let D := {p : B × B | p.2 = p.1}
  letI : SecondCountableTopology B := (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
  have hD : MeasurableSet D := (isClosed_eq continuous_snd continuous_fst).measurableSet
  have h0 : (mCircle.prod mCircle) D = 0 := by
    simpa [D,ae_iff] using offDiagonal mCircle
  have h1 : moment ha D = 0 := by
    rw [second_moment]
    exact withDensity_absolutelyContinuous _ _ h0
  have hm : Measurable (fun x => square ha x D) := (Measure.measurable_coe hD).comp (measurable_square ha)
  rw [moment, Measure.bind_apply hD (measurable_square ha).aemeasurable,
    lintegral_eq_zero_iff hm] at h1
  filter_upwards [h1] with x hx
  constructor
  intro z
  have he : ({z} : Set B) ×ˢ {z} ⊆ D := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    exact (show v = z from hv).trans (show u = z from hu).symm
  have h2 := measure_mono_null he (show square ha x D = 0 from hx)
  rw [square, Measure.prod_prod, mul_eq_zero] at h2
  exact h2.elim id id

end DiskDet.RadialMeasure
end

/-! The three-mark singularity for the radial circle chaos.
This is the boundary insertion factor from Appendix A, applied to the
constructed circle chaos. Identification with GFF boundary length remains
a separate mathematical step. -/
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
variable {a : ℝ} (ha : a ^ 2 < 2)

theorem limit_meas : Measurable (fun x => (limit ha x : Measure B)) :=
  measurable_subtype_coe.comp (measurable_limit ha)

/-- The intensity of the limiting measure is normalized arclength. -/
theorem intensity : (Pstd).bind (fun x => (limit ha x : Measure B)) = mCircle := by
  ext s hs
  rw [Measure.bind_apply hs (limit_meas ha).aemeasurable]
  have he : (∫ x, setMass ha s x ∂Pstd) = mCircle.real s :=
    (set_limit ha s).choose_spec.1
  have h := ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (setMass ha s)).integrable (by norm_num)) (mass_nonneg ha s)
  rw [he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  refine Eq.trans (lintegral_congr_ae ?_) h.symm
  filter_upwards [evaluation ha s hs] with x hx
  rw [← hx, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Values at the three roots are immaterial by atomlessness. -/
def insertion (a : ℝ) (z : B) :=
  Real.exp (-(a ^ 2 / 2) * Real.log ‖1 - z.val ^ 3‖)

theorem insertion_off_marks (a : ℝ) (z : B) (hz : z.val ^ 3 ≠ 1) :
    insertion a z = ‖1 - z.val ^ 3‖ ^ (-(a^2/2)) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))), mul_comm]
  rfl

theorem measurable_insertion (a : ℝ) : Measurable (insertion a) := by
  unfold insertion
  fun_prop

theorem insertion_point (a x : ℝ) : insertion a (point x) = angular a (3*x) := by
  have h : (point x).val ^ 3 = (point (3*x)).val := by
    simp only [point, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  rw [insertion, h, norm_sub_rev]
  rfl

include ha in
theorem insertion_integrable : Integrable (insertion a) mCircle := by
  have hi : IntervalIntegrable (angular a) volume (-π) (-π + 2*π) := by
    rw [show -π + 2*π = π by ring]
    exact angular_integrable ha
  have hi' := ((angular_periodic a).intervalIntegrable (by positivity)
    (by finiteness) hi (-π*3) (π*3)).comp_mul_left (c := 3)
  rw [mul_div_cancel_right₀ _ (by norm_num : (3 : ℝ) ≠ 0),
    mul_div_cancel_right₀ _ (by norm_num : (3 : ℝ) ≠ 0),
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])] at hi'
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  rw [arc, integrable_map_measure (measurable_insertion a).aestronglyMeasurable
    measurable_point.aemeasurable]
  simpa only [Function.comp_def,insertion_point] using hi'

def inserted (x : Ω) :=
  (limit ha x : Measure B).withDensity fun z => ENNReal.ofReal (insertion a z)

theorem inserted_measurable : Measurable (inserted ha) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [inserted, withDensity_apply _ hs, ← lintegral_indicator hs]
  exact (Measure.measurable_lintegral ((measurable_insertion a).ennreal_ofReal.indicator hs)).comp
    (limit_meas ha)

theorem mean_length :
    (∫⁻ x, inserted ha x Set.univ ∂Pstd) =
      ∫⁻ z, ENNReal.ofReal (insertion a z) ∂mCircle := by
  simp_rw [inserted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (Measure.lintegral_bind (limit_meas ha).aemeasurable
    (measurable_insertion a).ennreal_ofReal.aemeasurable).symm.trans
      (by rw [intensity ha])

theorem finite_positive :
    ∀ᵐ x ∂Pstd, 0 < inserted ha x Set.univ ∧ inserted ha x Set.univ < ⊤ ∧
      NoAtoms (inserted ha x) ∧ (inserted ha x).IsOpenPosMeasure := by
  have hm := (Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)
  have hf : (∫⁻ x, inserted ha x Set.univ ∂Pstd) < ⊤ :=
    (mean_length ha).trans_lt (insertion_integrable ha).lintegral_lt_top
  filter_upwards [ae_lt_top (f := fun x => inserted ha x Set.univ) hm hf.ne,
    atomless ha, full_support ha] with x hfin hn ho
  have hab : (limit ha x : Measure B) ≪ inserted ha x :=
    withDensity_absolutelyContinuous' (measurable_insertion a).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hp : (inserted ha x).IsOpenPosMeasure :=
    ⟨fun s hs hne h => ho.open_pos s hs hne (hab h)⟩
  exact ⟨pos_iff_ne_zero.mpr (hp.open_pos _ isOpen_univ ⟨point 0,trivial⟩),hfin,
    ⟨fun z => withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩,hp⟩

def perimeter (x : Ω) : ℝ := (inserted ha x).real Set.univ

theorem perimeter_integrable : Integrable (perimeter ha) Pstd := by
  have hm : Measurable (fun x => inserted ha x Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)
  exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    ((mean_length ha).trans_lt (insertion_integrable ha).lintegral_lt_top).ne

theorem power_integrable {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Integrable (fun x => (perimeter ha x)^p) Pstd := by
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  apply ((perimeter_integrable ha).add (integrable_const (1 : ℝ))).mono'
    ((hm.pow_const p).aestronglyMeasurable)
  filter_upwards with x
  have hx : 0 ≤ perimeter ha x := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  rcases le_total (perimeter ha x) 1 with h | h
  · exact (Real.rpow_le_one hx h hp).trans (le_add_of_nonneg_left hx)
  · exact (Real.rpow_le_rpow_of_exponent_le h hp').trans
      (by rw [Real.rpow_one]; exact le_add_of_nonneg_right zero_le_one)

end DiskDet.RadialMeasure
end

/-! The two-point energy of the three-mark insertion. For a² < 4/3 the
diagonal and both insertion singularities can be integrated together. -/
open MeasureTheory Filter Topology Real
open scoped ENNReal
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
variable {a : ℝ}

theorem single_energy (ha : a^2 < 2) :
    Integrable (fun p : B × B => insertion a p.1 * kernel a 1 p) (mCircle.prod mCircle) := by
  have hm := ((measurable_insertion a).comp (measurable_fst (β := B))).mul (measurable_kernel a 1)
  have hi := (integrable_prod_iff (measurable_kernel a 1).aestronglyMeasurable).mp (circle_energy ha)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hi.1] with z hz
    exact hz.const_mul (insertion a z)
  · let c := (ENNReal.ofReal (2*π))⁻¹
    refine ((insertion_integrable ha).mul_const
      (c.toReal * ∫ x in -π..π, angular a x)).congr ?_
    filter_upwards with z
    have hn (w : B) : ‖insertion a z * kernel a 1 (z,w)‖ = insertion a z * kernel a 1 (z,w) :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simp only [Function.comp_def,hn]
    rw [integral_const_mul, mCircle, integral_smul_measure, smul_eq_mul]
    have hmz : Measurable (fun w => kernel a 1 (z,w)) :=
      (measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)
    rw [arc, integral_map measurable_point.aemeasurable hmz.aestronglyMeasurable]
    simp only [angular_shift]
    rw [← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      intervalIntegral.integral_comp_sub_right]
    have he : (∫ x in -π..π, angular a x) = ∫ x in -π - z.val.arg..π - z.val.arg, angular a x := by
      simpa only [show -π + 2*π = π by ring, show -π - z.val.arg + 2*π = π - z.val.arg by ring]
        using (angular_periodic a).intervalIntegral_add_eq (-π) (-π - z.val.arg)
    rw [he]

private theorem three_exps (x y z : ℝ) :
    exp z * (exp x * exp y) ≤ exp (3/2*x)*exp (3/2*y) +
      exp (3/2*x)*exp (3/2*z) + exp (3/2*y)*exp (3/2*z) := by
  simp only [← Real.exp_add]
  by_cases h : z + (x+y) ≤ 3/2*x + 3/2*y
  · exact (exp_le_exp.mpr h).trans (by linarith [exp_pos (3/2*x + 3/2*z),exp_pos (3/2*y + 3/2*z)])
  by_cases h' : z + (x+y) ≤ 3/2*x + 3/2*z
  · exact (exp_le_exp.mpr h').trans (by linarith [exp_pos (3/2*x + 3/2*y), exp_pos (3/2*y + 3/2*z)])
  exact (exp_le_exp.mpr (show z+(x+y) ≤ 3/2*y+3/2*z by linarith)).trans
    (le_add_of_nonneg_left (by positivity))

theorem triple_energy (h : a^2 < 4/3) :
    Integrable (fun p : B × B => kernel a 1 p * (insertion a p.1 * insertion a p.2))
      (mCircle.prod mCircle) := by
  let b := √(3/2*a^2)
  have he : b^2 = 3/2*a^2 := Real.sq_sqrt (by positivity)
  have hb : b^2 < 2 := by linarith
  have hi := insertion_integrable hb
  have hs := single_energy hb
  have hm := measurable_insertion a
  apply (((hi.mul_prod hi).add hs).add hs.swap).mono'
    (((measurable_kernel a 1).mul ((hm.comp measurable_fst).mul
      (hm.comp measurable_snd))).aestronglyMeasurable)
  filter_upwards with p
  rcases p with ⟨z,w⟩
  have swap : kernel b 1 (w,z) = kernel b 1 (z,w) := by simp [kernel, norm_sub_rev z.val w.val]
  simp only [Function.comp_def, Prod.swap_prod_mk,Pi.add_apply,swap]
  rw [Real.norm_of_nonneg (show 0 ≤ kernel a 1 (z,w) * (insertion a z * insertion a w) by unfold kernel insertion; positivity)]
  simp only [kernel, insertion, he, show -(3/2*a^2/2) = 3/2 * (-(a^2/2)) by ring,
    mul_assoc (3/2 : ℝ)]
  exact three_exps _ _ _

variable (ha : a^2 < 2)

theorem inserted_second_moment :
    (∫⁻ x, (inserted ha x Set.univ)^2 ∂Pstd) =
      ∫⁻ p, ENNReal.ofReal (kernel a 1 p * (insertion a p.1 * insertion a p.2))
        ∂mCircle.prod mCircle := by
  let f := fun z => ENNReal.ofReal (insertion a z)
  have hf : Measurable f := (measurable_insertion a).ennreal_ofReal
  let g := fun p : B × B => f p.1 * f p.2
  have hg : Measurable g := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ p, g p ∂moment ha := by
      rw [moment, Measure.lintegral_bind (measurable_square ha).aemeasurable hg.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards with x
      rw [inserted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, pow_two]
      exact (lintegral_prod_mul (μ := (limit ha x : Measure B)) (ν := (limit ha x : Measure B))
        hf.aemeasurable hf.aemeasurable).symm
    _ = _ := by
      rw [second_moment, riesz, lintegral_withDensity_eq_lintegral_mul _
        (measurable_kernel a 1).ennreal_ofReal hg]
      apply lintegral_congr_ae
      filter_upwards with p
      rw [ENNReal.ofReal_mul (show 0 ≤ kernel a 1 p from (Real.exp_pos _).le),
        ENNReal.ofReal_mul (show 0 ≤ insertion a p.1 from (Real.exp_pos _).le)]
      rfl

theorem perimeter_sq_integrable (h : a^2 < 4/3) :
    Integrable (fun x => (perimeter ha x) ^ 2) Pstd := by
  have hm : Measurable (fun x => inserted ha x Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)
  have hfin := (inserted_second_moment ha).trans_lt (triple_energy h).lintegral_lt_top
  simpa only [ENNReal.toReal_pow,perimeter] using
    integrable_toReal_of_lintegral_ne_top (hm.pow_const (2:ℕ)).aemeasurable hfin.ne

theorem power_integrable_two (h : a^2 < 4/3) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2) :
    Integrable (fun x => (perimeter ha x)^p) Pstd := by
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  apply ((perimeter_sq_integrable ha h).add (integrable_const (1 : ℝ))).mono'
    ((hm.pow_const p).aestronglyMeasurable)
  filter_upwards with x
  have hx : 0 ≤ perimeter ha x := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  rcases le_total (perimeter ha x) 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 hp).trans (le_add_of_nonneg_left (sq_nonneg _))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hp').trans
      (by rw [Real.rpow_two]; exact le_add_of_nonneg_right zero_le_one)

theorem disk_bias_moment (hl : 1 ≤ a ^ 2) :
    Integrable (fun x => (perimeter ha x) ^ (4 / a^2 - 2)) Pstd ∧
      0 < ∫ x, (perimeter ha x) ^ (4 / a^2 - 2) ∂Pstd := by
  have h : 0 < a^2 := by linarith
  have hi : Integrable (fun x => (perimeter ha x) ^ (4 / a^2 - 2)) Pstd := by
    have h0 := sub_nonneg.mpr ((le_div_iff₀ h).mpr (by linarith) : (2 : ℝ) ≤ 4 / a^2)
    rcases lt_or_ge (a^2) (4/3) with hlt | hge
    · exact power_integrable_two ha hlt h0 (sub_le_iff_le_add.mpr
        ((div_le_iff₀ h).mpr (by linarith)))
    · exact power_integrable ha h0 (sub_le_iff_le_add.mpr
        ((div_le_iff₀ h).mpr (by linarith)))
  refine ⟨hi, ?_⟩
  have hp : ∀ᵐ x ∂Pstd, 0 < (perimeter ha x) ^ (4 / a^2 - 2) := by
    filter_upwards [finite_positive ha] with x hx
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne) _
  apply lt_of_le_of_ne (integral_nonneg_of_ae (hp.mono fun _ h => h.le))
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h => h.le) hi).mp h0.symm
  obtain ⟨x,hx,he⟩ := (hp.and hz).exists
  exact hx.ne' he

/-- Bias of the actual inserted radial measure by its perimeter moment. -/
def tilted : Measure Ω :=
  (Pstd).withDensity (DiskDet.Boundary.perimeterBias Pstd
    (fun x => (perimeter ha x).toNNReal) a)

theorem bias_mass (hl : 1 ≤ a^2) :
      (∫⁻ x, (((perimeter ha x).toNNReal ^ (4 / a^2 - 2) : NNReal) : ℝ≥0∞) ∂Pstd) =
        ENNReal.ofReal (∫ x, (perimeter ha x) ^ (4 / a^2 - 2) ∂Pstd) := by
  have hi := (disk_bias_moment ha hl).1
  have hnn (x : Ω) : 0 ≤ perimeter ha x := ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Real.rpow_nonneg (hnn x) _)]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [ENNReal.ofReal, Real.toNNReal_rpow_of_nonneg (hnn x)]

theorem tilt_probability (hl : 1 ≤ a^2) : IsProbabilityMeasure (tilted ha) := by
  have hp := (disk_bias_moment ha hl).2
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  have he := bias_mass ha hl
  exact DiskDet.Boundary.perimeterBias_isProbability _ hm.real_toNNReal a
    (he.symm ▸ (ENNReal.ofReal_pos.mpr hp).ne') (he.symm ▸ ENNReal.ofReal_ne_top)

/-- Normalization preserves full support and creates no atoms, including at the marks. -/
theorem unit_boundary :
    ∀ᵐ x ∂tilted ha, IsProbabilityMeasure (DiskDet.Boundary.unitPerimeter (inserted ha x)) ∧
      NoAtoms (DiskDet.Boundary.unitPerimeter (inserted ha x)) ∧
      (DiskDet.Boundary.unitPerimeter (inserted ha x)).IsOpenPosMeasure := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [finite_positive ha] with x hx
  obtain ⟨h0,hf,hn,ho⟩ := hx
  unfold DiskDet.Boundary.unitPerimeter
  refine ⟨⟨?_⟩, ⟨fun z => ?_⟩, ⟨fun s hs hne => ?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0.ne' hf.ne]
  · rw [Measure.smul_apply, measure_singleton, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hf.ne) (ho.open_pos s hs hne)

end DiskDet.RadialMeasure
end

/-! Integrable singular insertions commute with radial approximation.
The key is the common deterministic intensity of every cutoff and the limit.
All statements use the same realization of the harmonic field. -/
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding RadialPairMoment RadialWeak
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
set_option maxHeartbeats 500000

local instance circleCompact' : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

local instance circleCountable' : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

variable {a r : ℝ}
theorem cutoff_meas (a : ℝ) (hr : r ∈ I) :
    Measurable (fun x => (cutoff a r hr x : Measure B)) :=
  measurable_subtype_coe.comp (measurable_cutoff a hr)

theorem cutoff_intensity (a : ℝ) (hr : r ∈ I) :
    (Pstd).bind (fun x => (cutoff a r hr x : Measure B)) = mCircle := by
  ext s hs
  rw [Measure.bind_apply hs (cutoff_meas a hr).aemeasurable]
  have hi : Integrable (mass (mCircle.restrict s) a r) Pstd :=
    (integrable_approx (mCircle.restrict s) a hr).integral_prod_right
  have hn (x : Ω) : 0 ≤ mass (mCircle.restrict s) a r x :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine Eq.trans (lintegral_congr_ae (regular_ae.mono fun x hx =>
    cutoff_apply a hr s hs hx)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn), mean_mass _ _ hr,
    Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

section Estimate
variable {M : Ω → FiniteMeasure B} (hm : Measurable (fun x => (M x : Measure B)))
    (he : (Pstd).bind (fun x => (M x : Measure B)) = mCircle)
    {g : B → ℝ} (hg : Measurable g) (hi : Integrable g mCircle)
include hm he hg hi

theorem sample_integrable :
    ∀ᵐ x ∂Pstd, Integrable g (M x : Measure B) := by
  have hn := hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral
  rw [← he, Measure.lintegral_bind hm.aemeasurable hg.enorm.aemeasurable] at hn
  have hm' : Measurable (fun x => ∫⁻ z, ‖g z‖ₑ ∂(M x : Measure B)) :=
    (Measure.measurable_lintegral hg.enorm).comp hm
  filter_upwards [ae_lt_top hm' hn.ne] with x hx
  exact ⟨hg.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hx⟩

/-- The same estimate works for all radial scales and for the limiting chaos. -/
theorem approximation_error (f : B →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞}
    (hf : (∫⁻ z, ‖g z - f z‖ₑ ∂mCircle) ≤ δ * ENNReal.ofReal ε) :
    Pstd {x | ε ≤ dist (∫ z, g z ∂(M x : Measure B)) (∫ z, f z ∂(M x : Measure B))} ≤ δ := by
  let D := fun x => ∫⁻ z, ‖g z - f z‖ₑ ∂(M x : Measure B)
  have hd : Measurable D :=
    (Measure.measurable_lintegral (hg.sub f.continuous.measurable).enorm).comp hm
  have hle : (∫⁻ x, D x ∂Pstd) ≤ δ * ENNReal.ofReal ε := by
    unfold D
    rw [← Measure.lintegral_bind hm.aemeasurable
      (hg.sub f.continuous.measurable).enorm.aemeasurable,he]
    exact hf
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div hd.aemeasurable
    hε' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hε' ENNReal.ofReal_ne_top).mpr hle))
  filter_upwards [sample_integrable hm he hg hi] with x hx
  intro h
  change ε ≤ dist (∫ z, g z ∂(M x : Measure B)) (∫ z, f z ∂(M x : Measure B)) at h
  rw [dist_eq_norm, ← integral_sub hx (f.integrable _)] at h
  have ht := ENNReal.ofReal_le_ofReal h
  rw [ofReal_norm] at ht
  exact ht.trans (enorm_integral_le_lintegral_enorm (μ := (M x : Measure B)) (fun z => g z - f z))
end Estimate

theorem measurable_test (M : Ω → FiniteMeasure B)
    (hm : Measurable (fun x => (M x : Measure B))) (f : B →ᵇ ℝ) :
    Measurable (fun x => ∫ z, f z ∂(M x : Measure B)) := by
  simp_rw [fun x => integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (f.integrable (M x : Measure B))]
  exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp hm).ennreal_toReal


variable (ha : a^2 < 2)

/-- Every integrable Borel test, with no continuity requirement, converges
in probability under the radial approximation. -/
theorem integral_convergence {g : B → ℝ} (hg : Measurable g) (hi : Integrable g mCircle)
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    TendstoInMeasure Pstd (fun n x => ∫ z, g z ∂(cutoff a (v n) (hv n) x : Measure B)) atTop
      (fun x => ∫ z, g z ∂(limit ha x : Measure B)) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have he : 0 < ε / 3 := by positivity
  have hδ' := ENNReal.half_pos hδ.ne'
  have hδ'' := ENNReal.half_pos hδ'.ne'
  obtain ⟨f,hf,_⟩ := hi.exists_boundedContinuous_lintegral_sub_le
    (mul_ne_zero hδ''.ne' (ENNReal.ofReal_pos.mpr he).ne')
  let A := fun n x => ∫ z, f z ∂(cutoff a (v n) (hv n) x : Measure B)
  let L := fun x => ∫ z, f z ∂(limit ha x : Measure B)
  have htest : TendstoInMeasure Pstd A atTop L := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (measurable_test _ (cutoff_meas a (hv n)) f).aestronglyMeasurable)).mpr
    intro u hu
    obtain ⟨k,hk,hk'⟩ := converges ha v hv hl u hu
    exact ⟨k,hk,hk'.mono fun x hx => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hx f⟩
  filter_upwards [(tendstoInMeasure_iff_dist.mp htest _ he).eventually_le_const hδ'] with n hn
  have h1 := approximation_error (cutoff_meas a (hv n)) (cutoff_intensity a (hv n)) hg hi f he hf
  have h2 := approximation_error (limit_meas ha) (intensity ha) hg hi f he hf
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (le_trans (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) hn) ?_))
  · intro x hx
    simp only [Set.mem_setOf_eq,Set.mem_union] at hx ⊢
    by_contra! hc
    obtain ⟨⟨hx1,hx2⟩,hx3⟩ := hc
    rw [dist_comm] at hx2
    exact hx.not_gt ((dist_triangle4 _ (A n x) (L x) _).trans_lt (by
      dsimp only [A,L] at *
      linarith))
  · rw [ENNReal.add_halves, ENNReal.add_halves]


open Classical in
/-- Finite version of integration against a weight. On the null set where
the mass is infinite we take zero, explicitly tracked by weight_eq. -/
def weighted (w : B → ℝ) (μ : FiniteMeasure B) : FiniteMeasure B :=
  if h : Integrable w (μ : Measure B) then
    ⟨(μ : Measure B).withDensity (fun z => ENNReal.ofReal (w z)),
      isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral⟩
  else 0

theorem weight_eq {w : B → ℝ} {μ : FiniteMeasure B} (h : Integrable w (μ : Measure B)) :
    (weighted w μ : Measure B) = (μ : Measure B).withDensity (fun z => ENNReal.ofReal (w z)) := by
  rw [weighted, dif_pos h]
  rfl

theorem value_weighted {w : B → ℝ} (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    {μ : FiniteMeasure B} (h : Integrable w (μ : Measure B)) (f : C(B,ℝ)) :
    value (weighted w μ) f = ∫ z, w z * f z ∂(μ : Measure B) := by
  rw [value, weight_eq h, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (hp z), smul_eq_mul]

theorem weighted_test {w : B → ℝ} (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable w mCircle) (f : C(B,ℝ))
    (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    TendstoInMeasure Pstd
      (fun n x => value (weighted w (cutoff a (v n) (hv n) x)) f) atTop
      (fun x => value (weighted w (limit ha x)) f) := by
  have hi' : Integrable (fun z => w z * f z) mCircle := by
    simpa only [mul_comm] using hi.bdd_mul f.continuous.measurable.aestronglyMeasurable
      ⟨‖f‖,f.norm_coe_le_norm⟩
  apply (integral_convergence ha (hw.mul f.continuous.measurable) hi' v hv hl).congr
  · intro n
    filter_upwards [sample_integrable (cutoff_meas a (hv n)) (cutoff_intensity a (hv n)) hw hi]
      with x hx
    exact (value_weighted hw hp hx f).symm
  · filter_upwards [sample_integrable (limit_meas ha) (intensity ha) hw hi] with x hx
    exact (value_weighted hw hp hx f).symm

/-- An arbitrary nonnegative integrable Borel insertion gives weak
convergence in probability on the same noise space. -/
theorem weighted_convergence {w : B → ℝ} (hw : Measurable w) (hp : ∀ z, 0 ≤ w z)
    (hi : Integrable w mCircle) (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I)
    (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd
      (fun n x => weighted w (cutoff a (v n) (hv n) x)) (fun x => weighted w (limit ha x)) := by
  intro u hu
  obtain ⟨k,hk,he⟩ := simultaneous (fun j => weighted_test ha hw hp hi (test j) (v ∘ u)
    (fun n => hv (u n)) (hl.comp hu.tendsto_atTop))
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with x hx
  let M := fun n => weighted w (cutoff a (v (u (k n))) (hv (u (k n))) x)
  let L := weighted w (limit ha x)
  have H (j : ℕ) : Tendsto (fun n => value (M n) (test j)) atTop (𝓝 (value L (test j))) := hx j
  have h0 := H 0
  simp_rw [value_zero] at h0
  have h (j : ℕ) : Tendsto (fun n => value (M n) (tests B j)) atTop (𝓝 (value L (tests B j))) := by
    simp_rw [fun n => value_shift (M n) j, value_shift L j]
    exact (H (j+1)).sub ((H 0).const_mul _)
  obtain ⟨ρ,hρ⟩ := weak_exists h0 h
  have heq : ρ = L := unique_tests fun j => tendsto_nhds_unique
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ
      (BoundedContinuousFunction.mkOfCompact (tests B j))) (h j)
  rw [heq] at hρ
  exact hρ

/-- The factor |1-z³|^(-a²/2) at the three marks. -/
theorem inserted_convergence (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd
      (fun n x => weighted (insertion a) (cutoff a (v n) (hv n) x))
      (fun x => weighted (insertion a) (limit ha x)) :=
  weighted_convergence ha (measurable_insertion a) (fun _ => (Real.exp_pos _).le)
    (insertion_integrable ha) v hv hl

theorem inserted_version :
    ∀ᵐ x ∂Pstd, (weighted (insertion a) (limit ha x) : Measure B) = inserted ha x := by
  filter_upwards [sample_integrable (limit_meas ha) (intensity ha) (measurable_insertion a)
    (insertion_integrable ha)] with x hx
  exact weight_eq hx

theorem inserted_cutoff_version (a : ℝ) (hr : r ∈ I) (ha : a^2 < 2) :
    ∀ᵐ x ∂Pstd, (weighted (insertion a) (cutoff a r hr x) : Measure B) =
      (cutoff a r hr x : Measure B).withDensity (fun z => ENNReal.ofReal (insertion a z)) := by
  filter_upwards [sample_integrable (cutoff_meas a hr) (cutoff_intensity a hr)
    (measurable_insertion a) (insertion_integrable ha)] with x hx
  exact weight_eq hx

end DiskDet.RadialMeasure
end

/-! Normalization, absolute continuity and change of exponent for the radial measures. -/
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.RadialMeasure
open UniformEmbedding RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
variable {a : ℝ} (ha : a^2 < 2)

def bias : Ω → ℝ≥0∞ :=
  DiskDet.Boundary.perimeterBias Pstd (fun x => (perimeter ha x).toNNReal) a

theorem measurable_bias : Measurable (bias ha) := by
  have hm : Measurable (perimeter ha) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (inserted_measurable ha)).ennreal_toReal
  unfold bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  fun_prop

theorem bias_bounds (hl : 1 ≤ a^2) :
    ∀ᵐ x ∂Pstd, bias ha x ≠ 0 ∧ bias ha x ≠ ⊤ := by
  have hp := (disk_bias_moment ha hl).2
  have he := bias_mass ha hl
  filter_upwards [finite_positive ha] with x hx
  have h0 : 0 < (perimeter ha x).toNNReal :=
    Real.toNNReal_pos.mpr (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne)
  unfold bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  rw [he]
  exact ⟨(ENNReal.div_pos_iff.mpr ⟨ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos h0).ne',
    ENNReal.ofReal_ne_top⟩).ne', ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr hp).ne'⟩

theorem tilt_ae (hl : 1 ≤ a^2) : ae (tilted ha) = ae Pstd := by
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' (measurable_bias ha).aemeasurable
      ((bias_bounds ha hl).mono fun _ h => h.1)).ae_le

theorem change_exponent (hl : 1 ≤ a^2) {b : ℝ} (hb : b^2 < 2) :
    (tilted ha).withDensity (fun x => bias hb x / bias ha x) = tilted hb :=
  DiskDet.Boundary.ratio_reweights _ (measurable_bias ha) (measurable_bias hb)
    ((bias_bounds ha hl).mono fun _ h => h.1) ((bias_bounds ha hl).mono fun _ h => h.2)

theorem split_exponent (hl : 1 ≤ a^2) {b : ℝ} (hb : b^2 < 2)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    ((tilted ha).prod ν).withDensity (fun p => (bias hb p.1 / bias ha p.1) * w p.2) =
      (tilted hb).prod (ν.withDensity w) :=
  DiskDet.Boundary.split_weight _ _ (measurable_bias ha) (measurable_bias hb) hw
    ((bias_bounds ha hl).mono fun _ h => h.1) ((bias_bounds ha hl).mono fun _ h => h.2)

/-- Both measures in this change of law are probability measures. -/
theorem change_probability (hl : 1 ≤ a^2) {b : ℝ} (hb : b^2 < 2) (hlb : 1 ≤ b^2) :
    IsProbabilityMeasure (tilted ha) ∧ IsProbabilityMeasure (tilted hb) ∧
    (tilted ha).withDensity (fun x => bias hb x / bias ha x) = tilted hb :=
  ⟨tilt_probability ha hl, tilt_probability hb hlb, change_exponent ha hl hb⟩

local instance circleNonempty : Nonempty B := ⟨point 0⟩

theorem inserted_nonzero : ∀ᵐ x ∂Pstd, weighted (insertion a) (limit ha x) ≠ 0 := by
  filter_upwards [inserted_version ha, finite_positive ha] with x he hp
  intro h0
  rw [h0] at he
  exact hp.1.ne' (by rw [← he]; rfl)

theorem normalized_version :
    ∀ᵐ x ∂tilted ha, ((weighted (insertion a) (limit ha x)).normalize : Measure B) =
      DiskDet.Boundary.unitPerimeter (inserted ha x) := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [inserted_version ha, inserted_nonzero ha] with x he hn
  rw [← he, FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn]
  unfold DiskDet.Boundary.unitPerimeter
  rw [← FiniteMeasure.ennreal_mass, ← ENNReal.coe_inv ((weighted (insertion a) (limit ha x)).mass_nonzero_iff.mpr hn)]
  rfl

theorem normalized_convergence (v : ℕ → ℝ) (hv : ∀ n, v n ∈ I) (hl : Tendsto v atTop (𝓝 1)) :
    CriticalLength.InProbability (tilted ha)
      (fun n x => (weighted (insertion a) (cutoff a (v n) (hv n) x)).normalize)
      (fun x => (weighted (insertion a) (limit ha x)).normalize) := by
  intro u hu
  obtain ⟨k,hk,hk'⟩ := inserted_convergence ha v hv hl u hu
  refine ⟨k,hk,?_⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hk', inserted_nonzero ha] with x hx hn
  exact FiniteMeasure.tendsto_normalize_of_tendsto hx hn

end DiskDet.RadialMeasure
end

end
