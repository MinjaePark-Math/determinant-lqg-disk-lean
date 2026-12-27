import DiskDet.ChartLimit
import DiskDet.UniformEmbedding
import Mathlib.MeasureTheory.Measure.Support

/-! # Full support from Fourier tails and rotational symmetry

This is the support part of Lemma `lem:boundary-chaos`. A countable
subcover suffices in place of the finite subcover on the circle. Neither
an expectation bound nor a formula for the chaos dimension is required. -/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace DiskDet.CircleSupport
noncomputable section

variable {Ω X I : Type*} [m : MeasurableSpace Ω]
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure X}

omit [IsProbabilityMeasure P] in
/-- An open set of almost surely zero mass forces a transitive,
distributionally invariant random measure to vanish almost surely. -/
theorem vanishing_of_open (hμ : Measurable μ)
    (g : I → X → X) (hg : ∀ i, Continuous (g i))
    (htrans : ∀ x y : X, ∃ i, g i x = y)
    (hinv : ∀ i, P.map (fun ω => (μ ω).map (g i)) = P.map μ)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) (hz : ∀ᵐ ω ∂P, μ ω U = 0) :
    ∀ᵐ ω ∂P, μ ω univ = 0 := by
  have hm : MeasurableSet {ν : Measure X | ν U = 0} :=
    (Measure.measurable_coe ho.measurableSet) (measurableSet_singleton 0)
  have h0 : ∀ᵐ ν ∂P.map μ, ν U = 0 := (ae_map_iff hμ.aemeasurable hm).mpr hz
  have h1 (i : I) : ∀ᵐ ω ∂P, μ ω (g i ⁻¹' U) = 0 := by
    have ht := (Measure.measurable_map _ (hg i).measurable).comp hμ
    rw [← hinv i] at h0
    have ht' : Measurable (fun ω => (μ ω).map (g i)) := ht
    have h2 := (ae_map_iff ht'.aemeasurable hm).mp h0
    simpa only [Measure.map_apply (hg i).measurable ho.measurableSet] using h2
  have hcov : (⋃ i, g i ⁻¹' U) = univ := by
    obtain ⟨y, hy⟩ := hn
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := htrans x y
    exact mem_iUnion.mpr ⟨i, by rw [mem_preimage, hi]; exact hy⟩
  obtain ⟨T, hT, he⟩ := isOpen_iUnion_countable (fun i => g i ⁻¹' U)
    (fun i => ho.preimage (hg i))
  haveI : Countable T := hT.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ i : T, μ ω (g i.val ⁻¹' U) = 0 :=
    ae_all_iff.mpr (fun i => h1 i.val)
  filter_upwards [hall] with ω hω
  have h3 := measure_iUnion_null hω
  rw [Set.iUnion_subtype, he, hcov] at h3
  exact h3

/-- Tail versions can vary with the cutoff and the open set. A positive
probability of nonzero total mass suffices for *simultaneous* full support. -/
theorem full_support_of_tail_versions (hμ : Measurable μ)
    (g : I → X → X) (hg : ∀ i, Continuous (g i))
    (htrans : ∀ x y : X, ∃ i, g i x = y)
    (hinv : ∀ i, P.map (fun ω => (μ ω).map (g i)) = P.map μ)
    (hpos : 0 < P {ω | μ ω univ ≠ 0})
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s P)
    (ht : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ n, ∃ t : Set Ω,
      MeasurableSet[⨆ j ≥ n, s j] t ∧ {ω | μ ω U = 0} =ᵐ[P] t) :
    ∀ᵐ ω ∂P, (μ ω).IsOpenPosMeasure := by
  have hU (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) : ∀ᵐ ω ∂P, μ ω U ≠ 0 := by
    rcases ChartLimit.zero_one_of_tail_versions P s hs hind _ (ht U ho hn) with hz | hz
    · exact measure_eq_zero_iff_ae_notMem.mp hz
    have hm : MeasurableSet {ω | μ ω U = 0} :=
      ((Measure.measurable_coe ho.measurableSet).comp hμ) (measurableSet_singleton 0)
    have h0 : ∀ᵐ ω ∂P, μ ω U = 0 :=
      (ae_iff_measure_eq hm.nullMeasurableSet).mpr (hz.trans measure_univ.symm)
    exact False.elim (hpos.ne' (ae_iff.mp (vanishing_of_open hμ g hg htrans hinv ho hn h0)))
  obtain ⟨b, hb, hem, hB⟩ := exists_countable_basis X
  have hall : ∀ᵐ ω ∂P, ∀ U ∈ b, μ ω U ≠ 0 := by
    apply (ae_ball_iff hb).mpr
    intro U hU'
    exact hU U (hB.isOpen hU') (nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hU'))
  filter_upwards [hall] with ω hω
  constructor
  rintro V hV ⟨x, hx⟩
  obtain ⟨U, hu, _, hsub⟩ := hB.exists_subset_of_mem_open hx hV
  exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hω U hu)) (measure_mono hsub)).ne'

/-- Deleting finitely many Fourier coefficients may change the measure
by a sample-dependent positive density. There is no uniform upper bound on
these densities, and no joint measurability in the cutoff is needed. -/
def FourierTails (P : Measure Ω) (μ : Ω → Measure X) (s : ℕ → MeasurableSpace Ω) : Prop :=
  ∀ n, ∃ ν : Ω → Measure X, Measurable[⨆ j ≥ n, s j] ν ∧
    ∀ᵐ ω ∂P, ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ᵐ z ∂ν ω, f z ≠ 0) ∧
      μ ω = (ν ω).withDensity f

omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure P] in
theorem FourierTails.null_event {s : ℕ → MeasurableSpace Ω} (h : FourierTails P μ s)
    {U : Set X} (hU : MeasurableSet U) (n : ℕ) :
    ∃ t : Set Ω, MeasurableSet[⨆ j ≥ n, s j] t ∧ {ω | μ ω U = 0} =ᵐ[P] t := by
  obtain ⟨ν, hm, he⟩ := h n
  refine ⟨{ω | ν ω U = 0}, ?_, ?_⟩
  · exact ((Measure.measurable_coe hU).comp hm) (measurableSet_singleton 0)
  filter_upwards [he] with ω hω
  obtain ⟨f, hf, hpos, hμ⟩ := hω
  change (μ ω U = 0) = (ν ω U = 0)
  rw [hμ]
  exact propext ⟨fun hz => withDensity_absolutelyContinuous' hf.aemeasurable hpos hz,
    fun hz => withDensity_absolutelyContinuous _ _ hz⟩

open UniformEmbedding

/-- Rotation by a unit complex number. -/
def rotate (u z : Boundary) : Boundary :=
  ⟨u.val * z.val, by rw [norm_mul, u.property, z.property, mul_one]⟩

theorem continuous_rotate (u : Boundary) : Continuous (rotate u) := by
  unfold rotate
  fun_prop

theorem transitive_rotate (x y : Boundary) : ∃ u, rotate u x = y := by
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)
  refine ⟨⟨y.val / x.val, by rw [norm_div, x.property, y.property, div_one]⟩, ?_⟩
  exact Subtype.ext (div_mul_cancel₀ y.val hx)

/-- Full support of the circle measure. The tail laws after dropping n
Fourier coefficients may differ by arbitrary a.s. positive densities. -/
theorem circle_open_pos {C : Ω → Measure Boundary} (hm : Measurable C)
    (hinv : ∀ u, P.map (fun ω => (C ω).map (rotate u)) = P.map C)
    (hpos : 0 < P {ω | C ω univ ≠ 0})
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s P)
    (ht : FourierTails P C s) : ∀ᵐ ω ∂P, (C ω).IsOpenPosMeasure :=
  by
    letI : SecondCountableTopology Boundary :=
      (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
    exact full_support_of_tail_versions hm rotate continuous_rotate transitive_rotate hinv hpos
      s hs hind (fun _ hU _ => ht.null_event hU.measurableSet)

/-- The support assertion in Lemma A.2, for the unit circle with its
Euclidean topology. -/
theorem circle_full_support {C : Ω → Measure Boundary} (hm : Measurable C)
    (hinv : ∀ u, P.map (fun ω => (C ω).map (rotate u)) = P.map C)
    (hpos : 0 < P {ω | C ω univ ≠ 0})
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s P)
    (ht : FourierTails P C s) : ∀ᵐ ω ∂P, (C ω).support = univ := by
  filter_upwards [circle_open_pos hm hinv hpos s hs hind ht] with ω hω
  letI := hω
  exact Measure.support_eq_univ

omit [IsProbabilityMeasure P] [SecondCountableTopology X] in
/-- A positive continuous change of density after restoring the omitted
coefficients implies the tail hypothesis. -/
theorem fourierTails_of_continuous_shift {s : ℕ → MeasurableSpace Ω}
    (h : ∀ n, ∃ ν : Ω → Measure X, Measurable[⨆ j ≥ n, s j] ν ∧
      ∀ᵐ ω ∂P, ∃ u : X → ℝ, Continuous u ∧
        μ ω = (ν ω).withDensity (fun z => ENNReal.ofReal (Real.exp (u z)))) :
    FourierTails P μ s := by
  intro n
  obtain ⟨ν, hm, hν⟩ := h n
  refine ⟨ν, hm, ?_⟩
  filter_upwards [hν] with ω hω
  obtain ⟨u, hu, he⟩ := hω
  exact ⟨_, hu.measurable.exp.ennreal_ofReal,
    ae_of_all _ (fun z => (ENNReal.ofReal_pos.mpr (Real.exp_pos (u z))).ne'), he⟩

open Filter Topology

omit [IsProbabilityMeasure P] in
/-- It suffices to check rotation covariance on approximating measures.
The transformation of the noise may depend on the rotation. -/
theorem rotation_invariance_of_limit {C : Ω → FiniteMeasure Boundary}
    (hm : Measurable (fun ω => (C ω : Measure Boundary)))
    {ν : ℕ → Ω → FiniteMeasure Boundary}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ν n ω) atTop (𝓝 (C ω)))
    (hrot : ∀ u : Boundary, ∃ T : Ω → Ω, MeasurePreserving T P P ∧
      ∀ n, ∀ᵐ ω ∂P, ν n (T ω) = (ν n ω).map (rotate u)) (u : Boundary) :
    P.map (fun ω => (C ω : Measure Boundary).map (rotate u)) =
      P.map (fun ω => (C ω : Measure Boundary)) := by
  obtain ⟨T, ht, he⟩ := hrot u
  have h : ∀ᵐ ω ∂P, C (T ω) = (C ω).map (rotate u) := by
    filter_upwards [hlim, ht.quasiMeasurePreserving.ae hlim, ae_all_iff.mpr he]
      with ω hω hT heq
    have h' := FiniteMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => ν n ω) (C ω) hω (continuous_rotate u)
    exact tendsto_nhds_unique hT (h'.congr' (Eventually.of_forall fun n => (heq n).symm))
  calc
    _ = P.map ((fun ω => (C ω : Measure Boundary)) ∘ T) := by
      apply Measure.map_congr
      filter_upwards [h] with ω hω
      exact (congrArg FiniteMeasure.toMeasure hω).symm
    _ = _ := by rw [← Measure.map_map hm ht.measurable, ht.map_eq]

/-- Produce the radial full-support input of the one-mark obstruction
from a convergent subsequence, finite-scale rotations, nontriviality and
the independent Fourier tail data. -/
theorem radial_full_support {C : Ω → FiniteMeasure Boundary}
    (hm : Measurable (fun ω => (C ω : Measure Boundary)))
    (hpos : 0 < P {ω | (C ω : Measure Boundary) univ ≠ 0})
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s P)
    (ht : FourierTails P (fun ω => (C ω : Measure Boundary)) s)
    {ν : ℕ → Ω → FiniteMeasure Boundary}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ν n ω) atTop (𝓝 (C ω)))
    (hrot : ∀ u : Boundary, ∃ T : Ω → Ω, MeasurePreserving T P P ∧
      ∀ n, ∀ᵐ ω ∂P, ν n (T ω) = (ν n ω).map (rotate u))
    {base : Measure Boundary} {a : ℝ} {H : ℝ → Ω → Boundary → ℝ}
    (l r : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (hr : ∀ n, 0 ≤ l n ∧ 0 < r n ∧ r n < 1 ∧ 1 - r n ^ 2 = Real.exp (-(l n)))
    (hd : ∀ n ω, (ν n ω : Measure Boundary) = base.withDensity
      (fun z => ENNReal.ofReal (weight a (l n) (H (r n) ω z)))) :
    FullSupportChaos P base H a :=
  ⟨l, r, ν, C, hl, hr, hd, hlim,
    circle_open_pos hm (rotation_invariance_of_limit hm hlim hrot) hpos s hs hind ht⟩



/-- A rotation of the base measure preserving arclength transports a
density when the field satisfies the pointwise rotation rule. -/
theorem rotate_density {u : Boundary} {base : Measure Boundary}
    (hb : MeasurePreserving (rotate u) base base) {g h : Boundary → ℝ≥0∞}
    (hh : Measurable h) (he : ∀ z, h (rotate u z) = g z) :
    (base.withDensity g).map (rotate u) = base.withDensity h := by
  ext A hm
  rw [Measure.map_apply hb.measurable hm, withDensity_apply _ (hb.measurable hm),
    withDensity_apply _ hm, ← (hb.restrict_preimage hm).lintegral_comp hh]
  simp_rw [he]

omit [IsProbabilityMeasure P] in
/-- A rotation of the noise that intertwines each radial field evaluation
gives the required covariance of the approximating measures. -/
theorem radial_covariance {base : Measure Boundary} {a : ℝ} {H : ℝ → Ω → Boundary → ℝ}
    {ν : ℕ → Ω → FiniteMeasure Boundary} {l r : ℕ → ℝ}
    (hd : ∀ n ω, (ν n ω : Measure Boundary) = base.withDensity
      (fun z => ENNReal.ofReal (weight a (l n) (H (r n) ω z))))
    (hm : ∀ n ω, Measurable (H (r n) ω))
    (hb : ∀ u, MeasurePreserving (rotate u) base base)
    (hrot : ∀ u, ∃ T : Ω → Ω, MeasurePreserving T P P ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ z, H (r n) (T ω) (rotate u z) = H (r n) ω z) (u : Boundary) :
    ∃ T : Ω → Ω, MeasurePreserving T P P ∧
      ∀ n, ∀ᵐ ω ∂P, ν n (T ω) = (ν n ω).map (rotate u) := by
  obtain ⟨T, ht, he⟩ := hrot u
  refine ⟨T, ht, fun n => ?_⟩
  filter_upwards [he n] with ω hω
  apply Subtype.ext
  change (ν n (T ω) : Measure Boundary) = ((ν n ω).map (rotate u) : Measure Boundary)
  rw [FiniteMeasure.toMeasure_map, hd, hd]
  symm
  apply rotate_density (hb u)
  · have h := hm n (T ω)
    unfold weight
    fun_prop
  · intro z
    rw [hω]

end
end DiskDet.CircleSupport
