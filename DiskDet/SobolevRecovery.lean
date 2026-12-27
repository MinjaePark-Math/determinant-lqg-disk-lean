import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.FullFieldProjection
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Recovery on the open unit disk (Lemma 2.5)

We represent the real negative Sobolev space by the Riesz isometry
with the Dirichlet completion. Harmonicity is the weak equation against
the Laplacian of every compact smooth test. The recovery map depends
only on the smooth orthonormal family, independently of the charge and
the joint law of the harmonic and Gaussian terms.
-/

open Filter MeasureTheory Topology InnerProductSpace
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000

noncomputable section
namespace DiskDet.Sobolev
open Readout SequenceLaw

/-- Distributional harmonicity of an element of the dual, represented
by its Riesz vector. The sign is immaterial for this equation. -/
def WeakHarmonic (h : H0) : Prop := ∀ t : Test, readTest (negativeLap t) h = 0

theorem weakHarmonic_iff (h : H0) : WeakHarmonic h ↔ ∀ t : Test, coefficient t h = 0 := by
  unfold WeakHarmonic coefficient
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, inv_eq_zero, ne_of_gt (show (0 : ℝ) < 2 * Real.pi by positivity), false_or]

theorem isClosed_weakHarmonic : IsClosed {h | WeakHarmonic h} := by
  simp only [WeakHarmonic, Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_eq (readTest (negativeLap t)).continuous continuous_const

theorem weakHarmonic_plane (f : ℂ → ℝ) (hf : Continuous f) (hh : HarmonicOnNhd f D) :
    WeakHarmonic (observe (HarmonicMass.plane f hf)) :=
  (weakHarmonic_iff _).mpr fun t => coefficient_harmonic t f hf hh

theorem weakHarmonic_mode (j : ℕ) : WeakHarmonic (harmonicImage j) :=
  weakHarmonic_plane _ (HarmonicMass.continuous_mode j) (HarmonicMass.harmonic j D)

theorem weakHarmonic_one : WeakHarmonic oneImage :=
  weakHarmonic_plane _ continuous_const (fun _ _ =>
    ⟨contDiffAt_const, Filter.Eventually.of_forall (fun x => by
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_two_apply])⟩)

theorem WeakHarmonic.add {h k : H0} (hh : WeakHarmonic h) (hk : WeakHarmonic k) :
    WeakHarmonic (h + k) := fun t => by rw [map_add, hh t, hk t, add_zero]

theorem WeakHarmonic.smul {h : H0} (hh : WeakHarmonic h) (a : ℝ) :
    WeakHarmonic (a • h) := fun t => by rw [map_smul, hh t, smul_zero]

/-- The Gaussian harmonic series is weakly harmonic simultaneously for all
tests. Closedness avoids taking an uncountable intersection of full sets. -/
theorem weakHarmonic_series {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂source b, WeakHarmonic (field id harmonicImage x) := by
  have he : source b = (source 1).map (scale (1 / b)) :=
    (full_transport_law (by norm_num) hb).symm
  rw [he, TwoCharge.standard_source]
  apply (ae_map_iff (p := fun x => WeakHarmonic (field id harmonicImage x))
    (show Measurable (scale (1 / b)) by unfold scale; fun_prop).aemeasurable
    (isClosed_weakHarmonic.measurableSet.preimage (measurable_field id harmonicImage))).mpr
  filter_upwards [Quenched.gaussian_partial_ae harmonicImage harmonic_summable] with x hx
  rw [field_scale id harmonicImage x hx]
  apply WeakHarmonic.smul
  apply isClosed_weakHarmonic.mem_of_tendsto hx
  apply Eventually.of_forall
  intro n t
  change readTest (negativeLap t) (partialSum harmonicImage n x) = 0
  simp only [partialSum, map_sum, map_smul, fun i => weakHarmonic_mode i t,
    smul_zero, Finset.sum_const_zero]

/-- The Dirichlet coefficients are read by actual compact tests. -/
def coords (e : ℕ → Test) : H0 → TwoCharge.Seq :=
  FixedBoundary.coefficients (fun j => coefficient (e j))

theorem measurable_coords (e : ℕ → Test) : Measurable (coords e) :=
  FixedBoundary.measurable_coefficients _

/-- The first n Dirichlet modes as an element of the negative Sobolev space. -/
def projection (e : ℕ → Test) (n : ℕ) (w : H0) : H0 :=
  partialSum (bulk e) n (coords e w)

theorem projection_eq (e : ℕ → Test) (n : ℕ) (w : H0) :
    projection e n w = ∑ j ∈ Finset.range n,
      ((2 * Real.pi)⁻¹ * readTest (negativeLap (e j)) w) • observe (values (e j)) := rfl

theorem projection_add_harmonic (e : ℕ → Test) (n : ℕ) (w : H0) {h : H0}
    (hh : WeakHarmonic h) : projection e n (w + h) = projection e n w := by
  unfold projection coords FixedBoundary.coefficients
  simp only [map_add, (weakHarmonic_iff h).mp hh, add_zero]

/-- A single Borel residual map for every bulk scale, including zero. -/
def extractHarmonic (e : ℕ → Test) (w : H0) : H0 :=
  w - field id (bulk e) (coords e w)

theorem measurable_extractHarmonic (e : ℕ → Test) : Measurable (extractHarmonic e) :=
  measurable_id.sub ((measurable_field id (bulk e)).comp (measurable_coords e))

/-- The law of a standard zero-boundary Gaussian series. With a complete
orthonormal family this is the zero-boundary GFF of the manuscript. -/
def gaussianLaw (e : ℕ → Test) : ProbabilityMeasure H0 :=
  TwoCharge.block (bulk e) (source 1)

private theorem coordinates_standard (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e)) :
    MeasurePreserving (coords e) (gaussianLaw e).toMeasure (Loops.coordinateLaw 1) ∧
    (∀ᵐ g ∂(gaussianLaw e).toMeasure, field id (bulk e) (coords e g) = g) := by
  have hc : ∀ᵐ x ∂source 1, coords e (field id (bulk e) x) = x :=
    FixedBoundary.recover_bulk (bulk e) (bulk_summable e he) (fun j => coefficient (e j))
      (probes e he).bulk_v (by norm_num)
  change MeasurePreserving _ ((source 1).map (field id (bulk e))) _ ∧
    (∀ᵐ g ∂(source 1).map (field id (bulk e)), _)
  refine ⟨⟨measurable_coords e, ?_⟩, ?_⟩
  · rw [Measure.map_map (measurable_coords e) (measurable_field id _),
      Measure.map_congr (show coords e ∘ field id (bulk e) =ᵐ[source 1] id from hc),
      Measure.map_id, TwoCharge.standard_source]
  · apply (ae_map_iff (p := fun g => field id (bulk e) (coords e g) = g)
      (measurable_field id (bulk e)).aemeasurable
      (measurableSet_eq_fun ((measurable_field id _).comp (measurable_coords e))
        measurable_id)).mpr
    filter_upwards [hc] with x hx
    rw [hx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Lemma 2.5 on the disk. The standard Gaussian term is specified by its
law, with no independence required between it and the harmonic background.
For the paper's scale take a = 1/Q. The mean-square error is given at
every cutoff, and the same Borel map recovers the background almost surely. -/
theorem projection_recovery (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e))
    (a : ℝ) {G H : Ω → H0} (hG : MeasurePreserving G μ (gaussianLaw e).toMeasure)
    (hh : ∀ᵐ z ∂μ, WeakHarmonic (H z)) :
    let W := fun z => a • G z + H z
    (∀ᵐ z ∂μ, Tendsto (fun n => projection e n (W z)) atTop (𝓝 (a • G z))) ∧
    (∀ n, Integrable (fun z => ‖projection e n (W z) - a • G z‖ ^ 2) μ ∧
      (∫ z, ‖projection e n (W z) - a • G z‖ ^ 2 ∂μ) =
        a ^ 2 * ∑' j, ‖bulk e (j + n)‖ ^ 2) ∧
    Tendsto (fun n => ∫ z, ‖projection e n (W z) - a • G z‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Measurable (extractHarmonic e) ∧ (∀ᵐ z ∂μ, extractHarmonic e (W z) = H z) := by
  intro W
  obtain ⟨hX, hback⟩ := coordinates_standard e he
  let V := fun z => a • field id (bulk e) (coords e (G z))
  have hV : ∀ᵐ z ∂μ, V z = a • G z := by
    filter_upwards [hG.quasiMeasurePreserving.ae hback] with z hz
    exact congrArg (fun y => a • y) hz
  have hzero : ∀ᵐ z ∂μ, ∀ i, coefficient (e i) (H z) = 0 := by
    filter_upwards [hh] with z hz i
    exact (weakHarmonic_iff _).mp hz _
  have hr := TwoCharge.projection_recovery (bulk e) (bulk_summable e he)
    (fun j => coefficient (e j)) (probes e he).bulk_v a (hX.comp hG) hzero
  obtain ⟨ha, hi, ht⟩ := hr
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => projection e n (W z)) atTop (𝓝 (a • G z)) := by
    filter_upwards [ha, hV] with z hz hz'
    change Tendsto (fun n => projection e n (V z + H z)) atTop (𝓝 (V z)) at hz
    rw [hz'] at hz
    exact hz
  have heq (n : ℕ) : (fun z => ‖projection e n (V z + H z) - V z‖ ^ 2) =ᵐ[μ]
      (fun z => ‖projection e n (W z) - a • G z‖ ^ 2) := by
    filter_upwards [hV] with z hz
    rw [hz]
  refine ⟨hlim, fun n => ⟨(hi n).1.congr (heq n), (integral_congr_ae (heq n).symm).trans
    (hi n).2⟩, ht.congr' (Eventually.of_forall fun n => integral_congr_ae (heq n)),
    measurable_extractHarmonic e, ?_⟩
  filter_upwards [hlim] with z hz
  have hb : field id (bulk e) (coords e (W z)) = a • G z := hz.limUnder_eq
  rw [extractHarmonic, hb]
  exact add_sub_cancel_left _ _

section FixedBoundary

variable {B : Type*} [TopologicalSpace B] [TopologicalSpace.PseudoMetrizableSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

/-- Specialization of fixed-perimeter weighting to the disk Dirichlet
probes. The law of the harmonic distribution and its boundary record can
be arbitrary. The Gaussian bulk is attached independently by disk. -/
theorem fixed_boundary (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e))
    (ρ : ProbabilityMeasure (H0 × B)) (hh : ∀ᵐ z ∂ρ.toMeasure, WeakHarmonic z.1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ P : ℕ → ProbabilityMeasure (H0 × B),
      (∀ N, (P N).toMeasure =
        (FixedBoundary.disk (bulk e) ρ (source p)).toMeasure.withDensity
          (FixedBoundary.weight (fun j => coefficient (e j)) N p q)) ∧
      (∀ N, (P N).toMeasure.map Prod.snd = ρ.toMeasure.map Prod.snd) ∧
      Tendsto P atTop (𝓝 (FixedBoundary.disk (bulk e) ρ (source q))) := by
  refine FixedBoundary.fixed_boundary (bulk e) (bulk_summable e he) (fun j => coefficient (e j))
    (probes e he).bulk_v ρ ?_ hp hq
  filter_upwards [hh] with z hz i
  exact (weakHarmonic_iff _).mp hz _

end FixedBoundary

section Representatives

open Metric
open scoped ContDiff

/-- A distribution is represented by a function if the two agree on all
disk tests. No assumptions on the function outside the disk are needed. -/
def Represents (h : H0) (f : ℂ → ℝ) : Prop :=
  ∀ t : Test, readTest t h = ∫ z in D, f z * t.val z

theorem Represents.weakHarmonic {h : H0} {f : ℂ → ℝ} (hr : Represents h f)
    (hf : HarmonicOnNhd f D) : WeakHarmonic h := by
  intro t
  rw [hr]
  simp_rw [negativeLap_eq]
  exact DirichletEnergy.disk_harmonic_laplacian_test hf
    ((smooth t).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (inside t)

private theorem point_estimate {x : ℂ} (φ : ContDiffBump x)
    (hs : closedBall x φ.rOut ⊆ D) (f : ℂ → ℝ) (hf : ContinuousOn f D)
    (ε : ℝ) (hε : ∀ z ∈ closedBall x φ.rOut, dist (f z) (f x) ≤ ε) :
    dist (∫ z in D, f z * φ.normed volume z) (f x) ≤ ε := by
  have hz (z : ℂ) (h : z ∉ closedBall x φ.rOut) : φ.normed volume z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [φ.tsupport_normed_eq]
    exact h
  have hi : Integrable (fun z => f z * φ.normed volume z) volume := by
    have hsup : Function.support (fun z => f z * φ.normed volume z) ⊆
        closedBall x φ.rOut := by
      intro z h
      by_contra hn
      exact h (by simp [hz z hn])
    rw [← integrableOn_iff_integrable_of_support_subset hsup]
    exact ((hf.mono hs).mul φ.continuous_normed.continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)
  have hc (a : ℝ) : (∫ z, a * φ.normed volume z) = a := by
    rw [integral_const_mul, φ.integral_normed, mul_one]
  rw [dist_eq_norm, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z h => by simp [hz z (fun hm => h (hs hm))])]
  calc
    _ = ‖∫ z, f z * φ.normed volume z - f x * φ.normed volume z‖ := by
      rw [integral_sub hi (φ.integrable_normed.const_mul (f x)), hc]
    _ ≤ ∫ z, ε * φ.normed volume z := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.const_mul ε)
      apply ae_of_all
      intro z
      by_cases h : z ∈ closedBall x φ.rOut
      · rw [← sub_mul, norm_mul, ← dist_eq_norm, Real.norm_eq_abs (φ.normed volume z),
          abs_of_nonneg (φ.nonneg_normed z)]
        exact mul_le_mul_of_nonneg_right (hε z h) (φ.nonneg_normed z)
      · simp [hz z h]
    _ = _ := hc ε

private theorem point_tests (x : D) :
    ∃ t : ℕ → Test, ∀ f : ℂ → ℝ, ContinuousOn f D →
      Tendsto (fun n => ∫ z in D, f z * (t n).val z) atTop (𝓝 (f x)) := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (show D ∈ 𝓝 x.val from isOpen_ball.mem_nhds x.property)
  let φ (n : ℕ) : ContDiffBump x.val :=
    ⟨(r / (n + 1)) / 2, r / (n + 1), by positivity, half_lt_self (by positivity)⟩
  have hs (n : ℕ) : closedBall x.val (φ n).rOut ⊆ D :=
    (closedBall_subset_closedBall (show r / (n + 1) ≤ r from
      div_le_self hr.le (by simp))).trans hsub
  have hl : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := r)).div_atTop
      (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
  refine ⟨fun n => ⟨(φ n).normed volume, (φ n).contDiff_normed, ?_⟩, ?_⟩
  · rw [(φ n).tsupport_normed_eq]
    exact hs n
  intro f hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hf x x.property)
    (ε / 2) (half_pos hε)
  filter_upwards [hl.eventually (gt_mem_nhds hδ)] with n hn
  exact lt_of_le_of_lt (point_estimate (φ n) (hs n) f hf (ε / 2)
    (fun z hz => (hd (hs n hz) ((mem_closedBall.mp hz).trans_lt hn)).le)) (half_lt_self hε)

/-- Evaluation by shrinking normalized smooth tests. Defined by a Borel
limit operation even away from distributions with continuous representatives. -/
def pointValue (x : D) (h : H0) : ℝ :=
  limUnder atTop fun n => readTest ((point_tests x).choose n) h

theorem measurable_pointValue (x : D) : Measurable (pointValue x) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (readTest _).continuous.stronglyMeasurable

theorem pointValue_eq {h : H0} {f : ℂ → ℝ} (hr : Represents h f)
    (hf : ContinuousOn f D) (x : D) : pointValue x h = f x := by
  unfold pointValue
  apply Tendsto.limUnder_eq
  exact ((point_tests x).choose_spec f hf).congr' (Eventually.of_forall fun n =>
    (hr ((point_tests x).choose n)).symm)

/-- Measurable pointwise reconstruction on the whole open disk. -/
def extractValues (e : ℕ → Test) (w : H0) (x : D) : ℝ :=
  pointValue x (extractHarmonic e w)

theorem measurable_extractValues (e : ℕ → Test) : Measurable (extractValues e) :=
  measurable_pi_lambda _ fun x => (measurable_pointValue x).comp (measurable_extractHarmonic e)

/-- If the background is represented by a harmonic function on the disk,
one conull event works for every point of the disk simultaneously. -/
theorem projection_recovery_points (e : ℕ → Test) (he : Orthonormal ℝ (into ∘ e))
    (a : ℝ) {G H : Ω → H0} (hG : MeasurePreserving G μ (gaussianLaw e).toMeasure)
    {f : Ω → ℂ → ℝ} (hf : ∀ᵐ z ∂μ, Represents (H z) (f z) ∧ HarmonicOnNhd (f z) D) :
    Measurable (extractValues e) ∧
      (∀ᵐ z ∂μ, ∀ x : D, extractValues e (a • G z + H z) x = f z x) := by
  have hh : ∀ᵐ z ∂μ, WeakHarmonic (H z) := hf.mono (fun _ hz => hz.1.weakHarmonic hz.2)
  refine ⟨measurable_extractValues e, ?_⟩
  filter_upwards [(projection_recovery e he a hG hh).2.2.2.2, hf] with z hz hzf x
  unfold extractValues
  rw [hz]
  exact pointValue_eq hzf.1 (fun y hy =>
    (hzf.2 y hy).1.continuousAt.continuousWithinAt) x

end Representatives
end DiskDet.Sobolev
