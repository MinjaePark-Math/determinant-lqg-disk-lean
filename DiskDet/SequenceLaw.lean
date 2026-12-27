import DiskDet.Gaussian
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # The cutoff on an infinite Gaussian sequence

The observation space is the countable product of real Dirichlet coordinates,
with its product topology. All weights below are explicit functions on that space.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

noncomputable section

namespace DiskDet.SequenceLaw

open DiskDet.Gaussian

/-- Concatenate the retained coordinates and the infinite tail in their original order. -/
def joinBlocks {N : ℕ} (z : (Fin N → ℝ) × (ℕ → ℝ)) : ℕ → ℝ :=
  fun i => Sum.elim z.1 z.2 ((finSumNatEquiv N).symm i)

lemma measurable_join {N : ℕ} : Measurable (joinBlocks (N := N)) := by
  apply measurable_pi_lambda
  intro i
  unfold joinBlocks
  cases (finSumNatEquiv N).symm i with
  | inl j => exact (measurable_pi_apply j).comp measurable_fst
  | inr j => exact (measurable_pi_apply j).comp measurable_snd

private lemma sumJoin_map {A B : Type} (μ : A ⊕ B → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.infinitePi (fun a => μ (.inl a))).prod
      (Measure.infinitePi (fun b => μ (.inr b)))).map
      (fun z => Sum.elim z.1 z.2) = Measure.infinitePi μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hm : Measurable (fun z : (A → ℝ) × (B → ℝ) => Sum.elim z.1 z.2) := by
    apply measurable_pi_lambda
    rintro (a | b)
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  rw [Measure.map_apply hm (.pi s.countable_toSet ht)]
  have hpre :
      (fun z : (A → ℝ) × (B → ℝ) => Sum.elim z.1 z.2) ⁻¹' Set.pi (s : Set (A ⊕ B)) t =
        (Set.pi (s.toLeft : Set A) (fun a => t (.inl a))) ×ˢ
        (Set.pi (s.toRight : Set B) (fun b => t (.inr b))) := by
    ext z
    change (∀ i ∈ s, Sum.elim z.1 z.2 i ∈ t i) ↔
      (∀ a ∈ s.toLeft, z.1 a ∈ t (.inl a)) ∧ (∀ b ∈ s.toRight, z.2 b ∈ t (.inr b))
    constructor
    · intro h
      exact ⟨fun a ha => h (.inl a) (Finset.mem_toLeft.mp ha),
        fun b hb => h (.inr b) (Finset.mem_toRight.mp hb)⟩
    · rintro ⟨h₁,h₂⟩ (a | b) hi
      · exact h₁ a (Finset.mem_toLeft.mpr hi)
      · exact h₂ b (Finset.mem_toRight.mpr hi)
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i hi => ht (.inl i) (Finset.mem_toLeft.mp hi)),
    Measure.infinitePi_pi _ (fun i hi => ht (.inr i) (Finset.mem_toRight.mp hi))]
  exact (Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight s (fun i => μ i (t i))).symm

/-- Concatenating independent head and tail coordinates recovers their product law. -/
theorem join_law (N : ℕ) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin N => μ i).prod (Measure.infinitePi fun j => μ (N+j))).map
      joinBlocks = Measure.infinitePi μ := by
  classical
  let e := finSumNatEquiv N
  let f := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e
  have hsum := sumJoin_map (fun i => μ (e i))
  rw [Measure.infinitePi_eq_pi] at hsum
  have h := congrArg (Measure.map f) hsum
  rw [Measure.map_map f.measurable] at h
  · have hj : (f ∘ fun z : (Fin N → ℝ) × (ℕ → ℝ) => Sum.elim z.1 z.2) = joinBlocks := by
      funext z i
      obtain ⟨k,rfl⟩ := e.surjective i
      change MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e (Sum.elim z.1 z.2) (e k) =
        Sum.elim z.1 z.2 (e.symm (e k))
      rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]
    rw [hj] at h
    exact h.trans (Measure.infinitePi_map_piCongrLeft μ e)
  · apply measurable_pi_lambda
    rintro (a | b)
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd

/-- A density on the observation space pulls back to a density before taking its law. -/
theorem map_density_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ hs, withDensity_apply _ (hf hs),
    setLIntegral_map hs hg hf]
  rfl

/-- The unweighted sequence law of Dirichlet coefficients. -/
def source (p : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 (variance p)

/-- The first N coordinates have background charge q and the tail retains p. -/
def mixed (N : ℕ) (p q : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun i => gaussianReal 0 (variance (if i < N then q else p))

/-- Read the first N coordinates in the fixed order of the energy basis. -/
def firstModes (N : ℕ) (x : ℕ → ℝ) : Fin N → ℝ := fun i => x i

/-- The scalar determinant-power likelihood on the whole countable sequence. -/
def cutoff (N : ℕ) (p q : ℝ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (likelihood p q 0 0 (firstModes N x))

theorem weighted_sequence {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (source p).withDensity (cutoff N p q) = mixed N p q := by
  have hs : ((modes p (0 : Fin N → ℝ)).prod (source p)).map joinBlocks = source p :=
    join_law N (fun _ => gaussianReal 0 (variance p))
  have ht : ((modes q (0 : Fin N → ℝ)).prod (source p)).map joinBlocks = mixed N p q := by
    simpa [modes, source, mixed, Fin.is_lt, Nat.not_lt_of_ge (Nat.le_add_right _ _)] using
      join_law N (fun i => gaussianReal 0 (variance (if i < N then q else p)))
  have hmw : Measurable (fun y : Fin N → ℝ => ENNReal.ofReal (likelihood p q 0 0 y)) := by
    unfold likelihood ratio
    fun_prop
  have hpre : cutoff N p q ∘ joinBlocks =
      fun z : (Fin N → ℝ) × (ℕ → ℝ) => ENNReal.ofReal (likelihood p q 0 0 z.1) := by
    funext z
    have head_eq : firstModes N (joinBlocks z) = z.1 := by
      funext i
      simp only [firstModes, joinBlocks, finSumNatEquiv_symm_apply_fin, Sum.elim_inl]
    exact congrArg (fun x => ENNReal.ofReal (likelihood p q 0 0 x)) head_eq
  conv_lhs => rw [← hs, map_density_comp _ measurable_join (by unfold cutoff firstModes likelihood ratio; fun_prop),
    hpre]
  letI : IsProbabilityMeasure (modes p (0 : Fin N → ℝ)) := by unfold modes; infer_instance
  letI : IsProbabilityMeasure (source p) := by unfold source; infer_instance
  rw [← prod_withDensity_left hmw, weighted_modes hp hq, ht]

/-- Deterministic coupling of the cutoff with the original product: scale only its head. -/
def transport (N : ℕ) (p q : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < N then (p / q) * x j else x j

theorem measurable_transport (N : ℕ) (p q : ℝ) : Measurable (transport N p q) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j < N <;> simp [transport,h] <;> fun_prop

private lemma rescale_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (gaussianReal 0 (variance p)).map (fun x => p / q * x) = gaussianReal 0 (variance q) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  change (p / q) ^ 2 * (p ^ 2)⁻¹ = (q ^ 2)⁻¹
  field_simp

theorem transport_law (N : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (source p).map (transport N p q) = mixed N p q := by
  let f (j : ℕ) (x : ℝ) : ℝ := if j < N then p / q * x else x
  have hf (j : ℕ) : Measurable (f j) := by by_cases h : j < N <;> simp [f,h] <;> fun_prop
  change (Measure.infinitePi _).map (fun x j => f j (x j)) = mixed N p q
  rw [Measure.infinitePi_map_pi _ hf]
  unfold mixed
  congr 1
  funext i
  by_cases hi : i < N
  · simpa [f,hi] using rescale_one hp hq
  · simp [f,hi]

theorem full_transport_law {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (source p).map (fun x i => p / q * x i) = source q := by
  unfold source
  rw [Measure.infinitePi_map_pi _ (f := fun _ => fun y : ℝ => p/q*y) (fun _ => by fun_prop)]
  congr 1
  funext i
  exact rescale_one hp hq

open Filter

/-- Weak convergence of the weighted *infinite* coordinate measures, expressed
against every bounded continuous observable on the whole product space. -/
theorem weak_scalar_limit {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (F : (ℕ → ℝ) →ᵇ ℝ) :
    Tendsto (fun N => ∫ x, F x ∂(source p).withDensity (cutoff N p q)) atTop
      (𝓝 (∫ x, F x ∂source q)) := by
  simp_rw [weighted_sequence hp hq, ← transport_law _ hp hq]
  rw [← full_transport_law hp hq]
  have hm : Measurable (fun (x : ℕ → ℝ) i => p / q * x i) := by fun_prop
  simp_rw [integral_map (measurable_transport _ _ _).aemeasurable F.continuous.aestronglyMeasurable]
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  letI : IsProbabilityMeasure (source p) := by unfold source; infer_instance
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
  · intro n
    exact (F.continuous.measurable.comp (measurable_transport _ _ _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun x => F.norm_coe_le_norm _
  · apply ae_of_all
    intro x
    apply F.continuous.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    simp [transport,hn]

theorem measurable_firstModes (N : ℕ) : Measurable (firstModes N) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℕ))

theorem gaussian_prefix_law (N : ℕ) (q : ℝ) (m : ℕ → ℝ) :
    (Measure.infinitePi fun i => gaussianReal (m i) (variance q)).map (firstModes N) =
      modes q (firstModes N m) := by
  have h := congrArg (Measure.map (firstModes N))
    (join_law N (fun i => gaussianReal (m i) (variance q)))
  rw [Measure.map_map (measurable_firstModes N) measurable_join] at h
  have hfst : firstModes N ∘ joinBlocks = Prod.fst := by
    funext z i
    simp only [Function.comp_apply, firstModes, joinBlocks, finSumNatEquiv_symm_apply_fin,
      Sum.elim_inl]
  simpa [hfst, firstModes, modes] using h.symm

private theorem firstModes_law (N : ℕ) (q : ℝ) :
    (source q).map (firstModes N) = modes q 0 :=
  gaussian_prefix_law N q 0

/-- The boundary data are read together with the first N interior coefficients. -/
def markedHead {B : Type*} (N : ℕ) (z : B × (ℕ → ℝ)) : B × (Fin N → ℝ) :=
  (z.1, firstModes N z.2)

theorem measurable_markedHead {B : Type*} [MeasurableSpace B] (N : ℕ) :
    Measurable (markedHead (B := B) N) :=
  measurable_fst.prodMk ((measurable_firstModes _).comp measurable_snd)

theorem markedHead_law {B : Type*} [MeasurableSpace B] (boundary : Measure B)
    [SFinite boundary] (N : ℕ) (q : ℝ) :
    (boundary.prod (source q)).map (markedHead N) = boundary.prod (modes q 0) := by
  letI : IsProbabilityMeasure (source q) := by unfold source; infer_instance
  change (boundary.prod (source q)).map (Prod.map id (firstModes N)) = _
  rw [← Measure.map_prod_map boundary (source q) measurable_id (measurable_firstModes _),
    Measure.map_id, firstModes_law]

/-- The marked finite likelihoods determine the full joint law, for any boundary law. -/
theorem marked_cylinder_unique {B : Type*} [MeasurableSpace B] (boundary : Measure B)
    [IsProbabilityMeasure boundary] {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (candidate : Measure (B × (ℕ → ℝ)))
    (heads : ∀ N, candidate.map (markedHead N) = (boundary.prod (modes p 0)).withDensity
      (fun z => ENNReal.ofReal (likelihood p q 0 0 z.2))) :
    candidate = boundary.prod (source q) := by
  letI : IsProbabilityMeasure (source q) := by unfold source; infer_instance
  have hc (N : ℕ) : candidate.map (markedHead N) = (boundary.prod (source q)).map (markedHead N) := by
    rw [heads, boundary_times_weighted_modes boundary hp hq, markedHead_law]
  apply Eq.symm
  apply Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    generateFrom_measurableCylinders MeasurableSpace.isPiSystem_measurableSet isPiSystem_measurableCylinders
    boundary.toFiniteSpanningSetsIn
    ⟨fun _ => Set.univ, fun _ => univ_mem_measurableCylinders _, fun _ => measure_lt_top _ _,
      Set.iUnion_const _⟩
  intro s (hs : MeasurableSet s) t ht
  simp only [measurableCylinders_nat, Set.mem_iUnion, Set.mem_singleton_iff] at ht
  obtain ⟨n,T,hT,rfl⟩ := ht
  let restrictHead (y : Fin (n+1) → ℝ) (j : ↥(Finset.Iic n)) : ℝ :=
    y ⟨j, Nat.lt_succ_of_le (Finset.mem_Iic.mp j.property)⟩
  have hm : Measurable restrictHead := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hbox := congrArg (fun m : Measure (B × (Fin (n+1) → ℝ)) => m (s ×ˢ (restrictHead ⁻¹' T)))
    (hc (n+1))
  simp only [Measure.map_apply (measurable_markedHead _) (hs.prod (hm hT))] at hbox
  change candidate (s ×ˢ cylinder (Finset.Iic n) T) =
    (boundary.prod (source q)) (s ×ˢ cylinder (Finset.Iic n) T) at hbox
  simpa only [Measure.prod_prod] using hbox

/-- Applying the same measurable reconstruction to any two candidates therefore
gives the same law for the reconstructed surface and any recorded marks. -/
theorem reconstructed_law_unique {B S : Type*} [MeasurableSpace B] [MeasurableSpace S]
    (boundary : Measure B) [IsProbabilityMeasure boundary] {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (candidate : Measure (B × (ℕ → ℝ)))
    (heads : ∀ N, candidate.map (markedHead N) = (boundary.prod (modes p 0)).withDensity
      (fun z => ENNReal.ofReal (likelihood p q 0 0 z.2)))
    {reconstruct : B × (ℕ → ℝ) → S} (_hmeas : Measurable reconstruct) :
    candidate.map reconstruct = (boundary.prod (source q)).map reconstruct := by
  rw [marked_cylinder_unique boundary hp hq candidate heads]

end DiskDet.SequenceLaw
