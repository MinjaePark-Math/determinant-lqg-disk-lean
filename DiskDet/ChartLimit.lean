import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.ZeroOne

/-! # Independence and harmonic support in the critical chart limit

The approximating laws consist of a remainder with a boundary record and an
independent field with fixed law. Only their sum and the record are observed.
-/

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace DiskDet.ChartLimit

open ProbabilityTheory

section Marks

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A diffuse boundary measure is exactly one for which two independent
perimeter marks almost surely differ. -/
theorem noAtoms_iff_two_marks : NoAtoms μ ↔ ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
  constructor
  · intro h
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
    exact ae_of_all _ fun x => by
      rw [ae_iff]
      simp
  · intro h
    rw [ae_iff] at h
    constructor
    intro x
    have hle : ({x} : Set X) ×ˢ {x} ⊆ {z : X × X | ¬ z.1 ≠ z.2} := by
      rintro ⟨a, b⟩ ⟨rfl : a = x, rfl : b = a⟩
      simp
    have hzero : μ {x} * μ {x} = 0 := by
      rw [← Measure.prod_prod]
      exact le_antisymm ((measure_mono hle).trans h.le) bot_le
    simpa using hzero

/-- Conditional on any fixed diffuse boundary measure, three independent
samples from it define three distinct boundary marks almost surely. -/
theorem three_marks_distinct [NoAtoms μ] :
    ∀ᵐ z : X × X × X ∂μ.prod (μ.prod μ), z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 := by
  have hm : MeasurableSet {z : X × X × X | z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2} :=
    (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).measurableSet.compl.inter
      ((isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)).measurableSet.compl.inter
        (isClosed_eq (continuous_fst.comp continuous_snd)
          (continuous_snd.comp continuous_snd)).measurableSet.compl)
  apply (Measure.ae_prod_iff_ae_ae hm).2
  refine ae_of_all _ fun x => ?_
  have hx : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simp
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hx,
    measurePreserving_snd.quasiMeasurePreserving.ae hx,
    (noAtoms_iff_two_marks μ).mp inferInstance] with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

end Marks

/-- A test event which has a possibly different almost-sure tail version at
every cutoff has probability zero or one. The versions need not be chosen
consistently: their limsup is one simultaneous tail version. -/
theorem zero_one_of_tail_versions {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s μ)
    (event : Set Ω)
    (ht : ∀ n, ∃ t : Set Ω, MeasurableSet[⨆ j ≥ n, s j] t ∧ event =ᵐ[μ] t) :
    μ event = 0 ∨ μ event = 1 := by
  choose t htm ht' using ht
  let T : Set Ω := limsup (α := Set Ω) t atTop
  have hm : MeasurableSet[limsup s atTop] T := by
    dsimp only [T]
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    rw [← limsup_nat_add t n]
    apply @MeasurableSet.measurableSet_limsup Ω (⨆ j ≥ n, s j)
    intro j
    have hle : (⨆ k ≥ j + n, s k) ≤ ⨆ k ≥ n, s k :=
      iSup₂_le fun k hk => le_iSup_of_le k (le_iSup (fun _ : n ≤ k => s k) (by omega))
    exact hle _ (htm (j + n))
  have he : event =ᵐ[μ] T := by
    filter_upwards [ae_all_iff.mpr ht'] with x hx
    change (x ∈ event) = (x ∈ T)
    have hp : ∀ n, (x ∈ t n) ↔ (x ∈ event) := fun n => (iff_of_eq (hx n)).symm
    simp [T, mem_limsup_iff_frequently_mem, hp]
  rw [measure_congr he]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop hs hind hm

/-- Under the product law of a boundary variable and independent interior
coordinates, a jointly measurable tested boundary event with tail versions on
almost every fiber coincides almost surely with a measurable boundary event. -/
theorem boundary_event_of_tail_versions {X Ω : Type*} [MeasurableSpace X] [m : MeasurableSpace Ω]
    (base : Measure X) (noise : Measure Ω) [IsProbabilityMeasure noise]
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s noise)
    {event : Set (X × Ω)} (he : MeasurableSet event)
    (ht : ∀ᵐ x ∂base, ∀ n, ∃ t : Set Ω,
      MeasurableSet[⨆ j ≥ n, s j] t ∧ Prod.mk x ⁻¹' event =ᵐ[noise] t) :
    ∃ A : Set X, MeasurableSet A ∧ event =ᵐ[base.prod noise] Prod.fst ⁻¹' A := by
  let A := {x | noise (Prod.mk x ⁻¹' event) = 1}
  have hA : MeasurableSet A := (measurable_measure_prodMk_left he) (measurableSet_singleton 1)
  refine ⟨A, hA, ?_⟩
  change ∀ᵐ p ∂base.prod noise, (p ∈ event) = (p ∈ Prod.fst ⁻¹' A)
  have hm : MeasurableSet {p | (p ∈ event) = (p ∈ Prod.fst ⁻¹' A)} := by
    convert (he.inter (measurable_fst hA)).union (he.compl.inter (measurable_fst hA).compl) using 1
    ext p
    simp only [mem_setOf_eq, eq_iff_iff, mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [ht] with x hx
  rcases zero_one_of_tail_versions noise s hs hind _ hx with hzero | hone
  · have ha : x ∉ A := by simp [A, hzero]
    have hz : ∀ᵐ g ∂noise, g ∉ Prod.mk x ⁻¹' event := by simpa [ae_iff] using hzero
    filter_upwards [hz] with g hg
    simp [ha, show (x,g) ∉ event from hg]
  · have ha : x ∈ A := hone
    have hfull : ∀ᵐ g ∂noise, g ∈ Prod.mk x ⁻¹' event := by
      rw [ae_iff]
      change noise (Prod.mk x ⁻¹' event)ᶜ = 0
      rw [measure_compl (measurable_prodMk_left he) (measure_ne_top _ _), hone, measure_univ,
        tsub_self]
    filter_upwards [hfull] with g hg
    simp [ha, show (x,g) ∈ event from hg]

/-- A jointly measurable boundary observation tested by a countable
separating family is a measurable function of the boundary variable alone
as soon as each tested event has interior-tail versions at every cutoff. -/
theorem boundary_observation_of_tail_versions {X Ω Y : Type*}
    [MeasurableSpace X] [m : MeasurableSpace Ω] [MeasurableSpace Y]
    (base : Measure X) [IsProbabilityMeasure base] (noise : Measure Ω) [IsProbabilityMeasure noise]
    (s : ℕ → MeasurableSpace Ω) (hs : ∀ i, s i ≤ m) (hind : iIndep s noise)
    (f : X × Ω → Y) (hf : Measurable f) (tests : ℕ → Set Y) (hm : ∀ i, MeasurableSet (tests i))
    (separates : ∀ y y' : Y, (∀ i, y ∈ tests i ↔ y' ∈ tests i) → y = y')
    (ht : ∀ i, ∀ᵐ x ∂base, ∀ n, ∃ t : Set Ω, MeasurableSet[⨆ j ≥ n, s j] t ∧
      Prod.mk x ⁻¹' (f ⁻¹' tests i) =ᵐ[noise] t) :
    ∃ g : X → Y, Measurable g ∧ f =ᵐ[base.prod noise] g ∘ Prod.fst := by
  have htest (i : ℕ) := boundary_event_of_tail_versions base noise s hs hind (hf (hm i)) (ht i)
  choose A _hA hA using htest
  have good : ∀ᵐ z ∂base.prod noise, ∀ i, f z ∈ tests i ↔ z.1 ∈ A i := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hA i] with z hz using iff_of_eq hz
  have swapped : ∀ᵐ z ∂noise.prod base, ∀ i, f (z.2,z.1) ∈ tests i ↔ z.2 ∈ A i :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae good
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod swapped).exists
  refine ⟨fun x => f (x, w), hf.comp (measurable_id.prodMk measurable_const), ?_⟩
  filter_upwards [good, measurePreserving_fst.quasiMeasurePreserving.ae hw] with z hz hx
  exact separates _ _ fun i => (hz i).trans (hx i).symm

variable {E B : Type*}

/-- A bias, marking rule and change of chart selected by the boundary record
preserve a fixed independent field law if each chart preserves that law.
The record may include the random seed used to sample the marks. -/
theorem boundary_selected_chart {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] (base : Measure X) (noise : Measure G) [SFinite base] [SFinite noise]
    {weight : X → ℝ≥0∞} (hw : Measurable weight)
    [SFinite (base.withDensity weight)]
    {record : X → Y} (hr : Measurable record)
    {pull : X → G → G} (hp : Measurable (Function.uncurry pull))
    (hinv : ∀ᵐ x ∂base, noise.map (pull x) = noise) :
    (((base.prod noise).withDensity (fun z => weight z.1)).map
      (fun z => (record z.1, pull z.1 z.2))) =
        ((base.withDensity weight).map record).prod noise := by
  rw [← prod_withDensity_left hw]
  have hr' : MeasurePreserving record (base.withDensity weight)
      ((base.withDensity weight).map record) := ⟨hr, rfl⟩
  exact (hr'.skew_product hp ((withDensity_absolutelyContinuous base weight).ae_le hinv)).map_eq

/-- Simultaneous vanishing of all distributional test pairings is a closed
condition, even when the family of test functions is uncountable. -/
theorem closed_test_kernel {ι V : Type*} [TopologicalSpace E] [TopologicalSpace V]
    [T2Space V] [Zero V] (test : ι → E → V) (ht : ∀ i, Continuous (test i)) :
    IsClosed {x | ∀ i, test i x = 0} := by
  have h : {x | ∀ i, test i x = 0} = ⋂ i, {x | test i x = 0} := by ext; simp
  rw [h]
  exact isClosed_iInter fun i => isClosed_eq (ht i) continuous_const

/-- Add the independent field, retaining the perimeter record. -/
def assemble [Add E] (z : (E × B) × E) : E × B := (z.1.1 + z.2, z.1.2)

section Chart

variable [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [TopologicalSpace B]

private theorem continuous_assemble : Continuous (assemble (E := E) (B := B)) :=
  ((continuous_fst.comp continuous_fst).add continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)

variable [MeasurableSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace B] [BorelSpace B] [T2Space B] [SecondCountableTopology B]

/-- The joint field and boundary law obtained by adding independent noise. -/
noncomputable def markedSum (record : ProbabilityMeasure (E × B)) (noise : ProbabilityMeasure E) :
    ProbabilityMeasure (E × B) :=
  (record.prod noise).map continuous_assemble.measurable.aemeasurable

/-- Tightness of the observed marked fields and of the fixed Dirichlet law
implies tightness of the unobserved harmonic remainders together with their records. -/
theorem tight_remainders {ι : Type*} (records : ι → ProbabilityMeasure (E × B))
    (noise : ProbabilityMeasure E)
    (hobs : IsTightMeasureSet (range fun i => (markedSum (records i) noise).toMeasure))
    (hnoise : IsTightMeasureSet {noise.toMeasure}) :
    IsTightMeasureSet (range fun i => (records i).toMeasure) := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hobs hnoise ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨K, hK, hKmass⟩ := hobs (ε / 2) hhalf
  obtain ⟨C, hC, hCmass⟩ := hnoise (ε / 2) hhalf
  let subtract : (E × B) × E → E × B := fun z => (z.1.1 - z.2, z.1.2)
  have hs : Continuous subtract :=
    ((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  let A := subtract '' (K ×ˢ C)
  have hA : IsCompact A := (hK.prod hC).image hs
  refine ⟨A, hA, ?_⟩
  rintro _ ⟨i, rfl⟩
  let μ := (records i).prod noise
  have hsub : (Prod.fst ⁻¹' Aᶜ : Set ((E × B) × E)) ⊆
      assemble ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Cᶜ := by
    intro z hz
    by_contra! h
    apply hz
    refine ⟨(assemble z, z.2), ⟨?_, ?_⟩, ?_⟩
    · exact not_not.mp fun hz' => h (Or.inl hz')
    · exact not_not.mp fun hz' => h (Or.inr hz')
    · simp [subtract, assemble]
  have marg₁ : μ.toMeasure (Prod.fst ⁻¹' Aᶜ) = (records i).toMeasure Aᶜ := by
    rw [← Measure.map_apply measurable_fst hA.isClosed.measurableSet.compl]
    simp [μ]
  have marg₂ : μ.toMeasure (Prod.snd ⁻¹' Cᶜ) = noise.toMeasure Cᶜ := by
    rw [← Measure.map_apply measurable_snd hC.isClosed.measurableSet.compl]
    simp [μ]
  have obs : μ.toMeasure (assemble ⁻¹' Kᶜ) = (markedSum (records i) noise).toMeasure Kᶜ := by
    simp [markedSum, μ, ProbabilityMeasure.toMeasure_map, Measure.map_apply,
      continuous_assemble.measurable, hK.isClosed.measurableSet.compl]
  rw [← marg₁]
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
      rw [obs, marg₂]
      exact add_le_add (hKmass _ ⟨i, rfl⟩) (hCmass _ (mem_singleton _))
    _ = ε := ENNReal.add_halves _

variable [PseudoMetrizableSpace E] [PseudoMetrizableSpace B]

omit [T2Space E] [T2Space B] in
/-- Along any convergent subsequence of remainder laws, the observed limit
is the marked sum with independent noise. Support in a closed class (such as
the distributionally harmonic fields) passes to this limiting remainder. -/
theorem identify_critical_split {ι : Type*} {L : Filter ι} [NeBot L]
    (records : ι → ProbabilityMeasure (E × B)) (noise : ProbabilityMeasure E)
    {limit record : ProbabilityMeasure (E × B)} (S : Set E) (hS : IsClosed S)
    (hsupp : ∀ i, (records i).toMeasure (Prod.fst ⁻¹' Sᶜ) = 0)
    (hconv : Tendsto records L (𝓝 record))
    (hcritical : Tendsto (fun i => markedSum (records i) noise) L (𝓝 limit)) :
    record.toMeasure (Prod.fst ⁻¹' Sᶜ) = 0 ∧ limit = markedSum record noise := by
  constructor
  · have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv
      (hS.isOpen_compl.preimage (continuous_fst : Continuous (Prod.fst : E × B → E)))
    simpa only [hsupp, Filter.liminf_const, nonpos_iff_eq_zero] using h
  · apply tendsto_nhds_unique hcritical
    apply ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ _ continuous_assemble
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hconv.prodMk_nhds (tendsto_const_nhds (x := noise)))

/-- The existence argument for the critical splitting. The compactness input
is the usual subsequence conclusion of Prokhorov's theorem for *arbitrary*
uniformly tight probability laws on the record space. No subsequential
remainder or limiting independent decomposition is part of the hypotheses. -/
theorem exists_critical_split (records : ℕ → ProbabilityMeasure (E × B))
    (noise : ProbabilityMeasure E) (critical : ProbabilityMeasure (E × B))
    (S : Set E) (hS : IsClosed S)
    (hsupp : ∀ n, (records n).toMeasure (Prod.fst ⁻¹' Sᶜ) = 0)
    (hconv : Tendsto (fun n => markedSum (records n) noise) atTop (𝓝 critical))
    (hobs : IsTightMeasureSet (range fun n => (markedSum (records n) noise).toMeasure))
    (hnoise : IsTightMeasureSet {noise.toMeasure})
    (compactness : ∀ p : ℕ → ProbabilityMeasure (E × B),
      IsTightMeasureSet (range fun n => (p n).toMeasure) →
      ∃ q : ProbabilityMeasure (E × B), ∃ s : ℕ → ℕ,
        StrictMono s ∧ Tendsto (fun n => p (s n)) atTop (𝓝 q)) :
    ∃ record : ProbabilityMeasure (E × B),
      record.toMeasure (Prod.fst ⁻¹' Sᶜ) = 0 ∧ critical = markedSum record noise := by
  obtain ⟨q, s, hs, hq⟩ := compactness records (tight_remainders records noise hobs hnoise)
  exact ⟨q, identify_critical_split (fun n => records (s n)) noise S hS (fun n => hsupp (s n))
    hq (hconv.comp hs.tendsto_atTop)⟩

end Chart

end DiskDet.ChartLimit
