import DiskDet.SubcriticalRecovery
import DiskDet.ChartLimit

/-! # Boundary lengths determined by the harmonic component

Locality of measurable approximations implies invariance under each
finite deletion of bulk coefficients. Kolmogorov's tail law then gives
a Borel harmonic-only version, also at a coupled limit in probability.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.LocalBoundary
open Sobolev ModeChange.Subcritical ModeChange.TranslationTail CriticalLength

local notation "Pstd" => Loops.coordinateLaw 1

def coord (j : ℕ) : MeasurableSpace Seq := MeasurableSpace.comap (fun x => x j) inferInstance

theorem coord_le (j : ℕ) : coord j ≤ (inferInstance : MeasurableSpace Seq) :=
  (measurable_pi_apply j).comap_le

theorem independent : iIndep coord Pstd :=
  iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
    (X := fun (_ : ℕ) (z : ℝ) => z) (fun _ => measurable_id)

def erase (n : ℕ) (x : Seq) (j : ℕ) : ℝ := if j < n then 0 else x j

open SequenceLaw

theorem join_std (n : ℕ) :
    ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).prod Pstd).map joinBlocks = Pstd :=
  join_law n (fun _ => gaussianReal 0 1)

def drop (n : ℕ) (x : Seq) (j : ℕ) := x (n+j)

theorem measurable_drop (n : ℕ) : Measurable[⨆ j ≥ n, coord j] (drop n) := by
  refine @measurable_pi_lambda Seq ℕ (fun _ => ℝ) (⨆ j ≥ n, coord j) _ (drop n) ?_
  intro j t ht
  exact (show coord (n+j) ≤ ⨆ j ≥ n, coord j from le_iSup_of_le (n+j)
    (le_iSup_of_le (Nat.le_add_right n j) le_rfl)) _ ⟨t,ht,rfl⟩

theorem drop_join {n : ℕ} (z : Fin n → ℝ) (y : Seq) :
    drop n (joinBlocks (z,y)) = y := by
  funext j
  simp [drop, joinBlocks]

theorem erase_join {n : ℕ} (z w : Fin n → ℝ) (y : Seq) :
    erase n (joinBlocks (z,y)) = erase n (joinBlocks (w,y)) := by
  funext j
  by_cases h : j < n
  · simp [erase, h]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    simp [erase, joinBlocks]

abbrev Length := FiniteMeasure Boundary

def source : Measure (Seq × Seq) := (Pstd).prod Pstd

instance : IsProbabilityMeasure source := by unfold source; infer_instance

def G (B : SmoothBasis) := Readout.field id (bulk B.e)

def W (B : SmoothBasis) (w : Seq × Seq) : H0 := Raw.harmonicPart w.1 + G B w.2

/-- A local observation is eventually unchanged by every perturbation
whose support lies in a prescribed compact subset of the open disk. -/
def Local (A : ℕ → H0 → Length) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ k in atTop,
    ∀ (f : Test), tsupport f.val ⊆ K → ∀ w, A k (w + observe (values f)) = A k w

theorem deletion (B : SmoothBasis) {A : ℕ → H0 → Length} (hA : Local A) (n : ℕ) :
    ∀ᵐ y ∂Pstd, ∀ x : Seq, ∀ᶠ k in atTop,
      A k (W B (x, erase n y)) = A k (W B (x,y)) := by
  filter_upwards [Quenched.gaussian_partial_ae _ (bulk_summable B.e B.ortho)] with y hy
  intro x
  let f : Test := -(∑ j ∈ Finset.range n, y j • B.e j)
  have he : erase n y = Readout.splice 1 0 n y := by
    funext j
    simp [erase, Readout.splice]
  have h : G B (erase n y) = G B y + observe (values f) := by
    unfold G
    rw [he, Readout.field_splice id strictMono_id _ _ hy, Readout.field,
      show limUnder atTop (fun m => Readout.partialSum (bulk B.e) (id m) y) = _
        from hy.limUnder_eq]
    simp [f, map_sum, map_smul, Readout.partialSum, bulk]
  filter_upwards [hA _ (compact f) (inside f)] with k hk
  unfold W
  simp only [h, ← add_assoc]
  exact hk f (Set.Subset.rfl) _


theorem tail_event {f : Seq → Length} (hf : Measurable f) (B : SmoothBasis)
    (x : Seq) {A : ℕ → H0 → Length} (hA : Local A) {v : ℕ → ℕ} (hv : StrictMono v)
    (h : ∀ᵐ y ∂Pstd, Tendsto (fun i => A (v i) (W B (x,y))) atTop (𝓝 (f y)))
    (n : ℕ) (t : Set Length) (ht : MeasurableSet t) :
    ∃ T : Set Seq, MeasurableSet[⨆ j ≥ n, coord j] T ∧ f ⁻¹' t =ᵐ[Pstd] T := by
  let J := joinBlocks (N := n)
  let P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have H : ∀ᵐ p ∂P.prod Pstd,
      Tendsto (fun i => A (v i) (W B (x, erase n (J p)))) atTop (𝓝 (f (J p))) := by
    refine ae_of_ae_map (p := fun y => Tendsto (fun i => A (v i) (W B (x, erase n y)))
      atTop (𝓝 (f y))) measurable_join.aemeasurable ?_
    rw [join_std]
    filter_upwards [h, deletion B hA n] with y hy hd
    exact hy.congr' ((hv.tendsto_atTop.eventually (hd x)).mono fun _ he => he.symm)
  obtain ⟨z,hz⟩ := (Measure.ae_ae_of_ae_prod H).exists
  let g := fun y => f (J (z,y))
  have hg : Measurable g := hf.comp (measurable_join.comp (measurable_const.prodMk measurable_id))
  refine ⟨drop n ⁻¹' (g ⁻¹' t), measurable_drop n (hg ht), ?_⟩
  have hd : Measurable (drop n) := by unfold drop; fun_prop
  rw [← join_std n]
  have hm : MeasurableSet {y | (f ⁻¹' t) y = (drop n ⁻¹' (g ⁻¹' t)) y} := by
    have h₁ := hf ht
    have h₂ := hd (hg ht)
    convert (h₁.inter h₂).union (h₁.compl.inter h₂.compl) using 1
    ext y
    simp only [Set.mem_setOf, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, eq_iff_iff]
    tauto
  apply (ae_map_iff measurable_join.aemeasurable hm).mpr
  filter_upwards [H, measurePreserving_snd.quasiMeasurePreserving.ae hz] with p hp hp'
  rcases p with ⟨w,y⟩
  have hx : f (J (w,y)) = f (J (z,y)) := by
    apply tendsto_nhds_unique hp
    simpa only [J, erase_join z w y] using hp'
  apply propext
  change f (J (w,y)) ∈ t ↔ f (J (z,drop n (J (w,y)))) ∈ t
  rw [drop_join, hx]

theorem via_tail (B : SmoothBasis) (A : ℕ → H0 → Length) (hA : Local A)
    (f : Seq × Seq → Length) (hf : Measurable f)
    (hc : InProbability source (fun k w => A k (W B w)) f)
    (tests : ℕ → Set Length) (hm : ∀ i, MeasurableSet (tests i))
    (sep : ∀ y y', (∀ i, y ∈ tests i ↔ y' ∈ tests i) → y = y') :
    ∃ g : Seq → Length, Measurable g ∧ f =ᵐ[source] g ∘ Prod.fst := by
  obtain ⟨v,hv,ht⟩ := hc id strictMono_id
  apply ChartLimit.boundary_observation_of_tail_versions Pstd Pstd coord coord_le independent
    f hf tests hm sep
  intro i
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
  intro n
  exact tail_event (hf.comp measurable_prodMk_left) B x hA hv hx n (tests i) (hm i)

theorem recover (B : SmoothBasis) (A : ℕ → H0 → Length) (hA : Local A)
    (f : Seq × Seq → Length) (hf : Measurable f)
    (hc : InProbability source (fun k w => A k (W B w)) f)
    (tests : ℕ → Set Length) (hm : ∀ i, MeasurableSet (tests i))
    (sep : ∀ y y', (∀ i, y ∈ tests i ↔ y' ∈ tests i) → y = y') :
    ∃ R : H0 → Length, Measurable R ∧
      ∀ᵐ w ∂source, f w = R (Raw.harmonicPart w.1) := by
  obtain ⟨g,hg,he⟩ := via_tail B A hA f hf hc tests hm sep
  refine ⟨g ∘ Raw.read B, hg.comp (Raw.measurable_read B), ?_⟩
  filter_upwards [he, measurePreserving_fst.quasiMeasurePreserving.ae
    HarmonicMass.gaussian_field_ae] with w hw h
  rw [hw, Function.comp_apply, Function.comp_apply,
    Raw.read_harmonic B h.2.2.1.summable]

theorem critical (R : ℕ → H0 → Length)
    (f : Seq × Seq → Length)
    (hc : InProbability source (fun k w => R k (Raw.harmonicPart w.1)) f)
    (hf : Measurable f) (B : SmoothBasis) :
    ∃ J : H0 → Length, Measurable J ∧
      ∀ᵐ w ∂source, f w = J (Raw.harmonicPart w.1) := by
  obtain ⟨v,_,ht⟩ := hc id strictMono_id
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht)).exists
  refine ⟨fun h => f (Raw.read B h, y), hf.comp
    ((Raw.measurable_read B).prodMk measurable_const), ?_⟩
  filter_upwards [ht, measurePreserving_fst.quasiMeasurePreserving.ae hy,
    measurePreserving_fst.quasiMeasurePreserving.ae HarmonicMass.gaussian_field_ae] with w hw hx h
  rw [Raw.read_harmonic B h.2.2.1.summable]
  exact tendsto_nhds_unique hw hx

open MeasurableSpace in
private theorem determining :
    ∃ S : Set (Set Boundary), Set.univ ∈ S ∧ S.Countable ∧ IsPiSystem S ∧
      generateFrom S = (inferInstance : MeasurableSpace Boundary) := by
  classical
  let G := countableGeneratingSet Boundary
  letI : Countable G := countable_countableGeneratingSet.to_subtype
  let A : Finset G → Set Boundary := fun F => ⋂ i ∈ F, i.val
  refine ⟨Set.range A, ⟨∅, by simp [A]⟩, Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp only [A, Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff]
    grind
  · apply le_antisymm
    · apply generateFrom_le
      rintro _ ⟨s,rfl⟩
      exact MeasurableSet.biInter s.countable_toSet
        (fun i _ => measurableSet_countableGeneratingSet i.property)
    · rw [← generateFrom_countableGeneratingSet (α := Boundary)]
      apply generateFrom_mono
      intro t ht
      exact ⟨{⟨t,ht⟩}, Finset.set_biInter_singleton _ (fun i : G => i.val)⟩


theorem tests_exist :
    ∃ t : ℕ → Set Length, (∀ i, MeasurableSet (t i)) ∧
      ∀ y y', (∀ i, y ∈ t i ↔ y' ∈ t i) → y = y' := by
  obtain ⟨S,hu,hS,hpi,hgen⟩ := determining
  letI : Countable S := hS.to_subtype
  letI : Nonempty S := ⟨⟨Set.univ,hu⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (S × ℚ)
  let t : ℕ → Set Length := fun i =>
    {μ | ((μ : Measure Boundary) (e i).1.val).toReal < ((e i).2 : ℝ)}
  refine ⟨t, ?_, ?_⟩
  · intro i
    have hm := hgen.le _ (MeasurableSpace.measurableSet_generateFrom (e i).1.property)
    exact measurableSet_lt
      ((Measure.measurable_coe hm).comp measurable_subtype_coe).ennreal_toReal measurable_const
  intro y y' h
  apply FiniteMeasure.toMeasure_injective
  refine Measure.ext_of_generateFrom_of_cover_subset (T := {Set.univ}) hgen.symm hpi
    (Set.singleton_subset_iff.mpr hu) (Set.countable_singleton _) (by simp)
    (fun _ _ => measure_ne_top _ _) ?_
  intro s hs
  have hq (q : ℚ) : ((y : Measure Boundary) s).toReal < q ↔
      ((y' : Measure Boundary) s).toReal < q := by
    obtain ⟨i,hi⟩ := he (⟨s,hs⟩,q)
    have h' := h i
    simpa only [t, Set.mem_setOf_eq, hi] using h'
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact h₂.not_ge ((hq q).mpr h₁).le
  · by_contra! hlt
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hlt
    exact h₂.not_ge ((hq q).mp h₁).le

/-- A.3 for a length obtained in probability from local approximants.
The output is a measurable function on the actual weak disk space. -/
theorem harmonic_only (B : SmoothBasis) (A : ℕ → H0 → Length) (hA : Local A)
    (f : Seq × Seq → Length) (hf : Measurable f)
    (hc : InProbability source (fun k w => A k (W B w)) f) :
    ∃ R : H0 → Length, Measurable R ∧
      ∀ᵐ w ∂source, f w = R (Raw.harmonicPart w.1) := by
  obtain ⟨t,hm,hs⟩ := tests_exist
  exact recover B A hA f hf hc t hm hs

/-- A.3 at a coupled critical limit. The deterministic scaling constants
may be included in the subcritical observations. -/
theorem coupled_limit (B : SmoothBasis) (A : ℕ → ℕ → H0 → Length) (hA : ∀ j, Local (A j))
    (f : ℕ → Seq × Seq → Length) (hf : ∀ j, Measurable (f j))
    (hc : ∀ j, InProbability source (fun k w => A j k (W B w)) (f j))
    (F : Seq × Seq → Length) (hF : Measurable F) (hlim : InProbability source f F) :
    ∃ R : H0 → Length, Measurable R ∧
      ∀ᵐ w ∂source, F w = R (Raw.harmonicPart w.1) := by
  choose R _hm hR using fun j => harmonic_only B (A j) (hA j) (f j) (hf j) (hc j)
  refine critical R F ?_ hF B
  intro u hu
  obtain ⟨v,hv,ht⟩ := hlim u hu
  refine ⟨v,hv, ?_⟩
  filter_upwards [ht, ae_all_iff.mpr hR] with w hw he
  exact hw.congr' (Eventually.of_forall fun n => he _)

end DiskDet.LocalBoundary
