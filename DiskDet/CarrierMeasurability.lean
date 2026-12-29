import DiskDet.PerimeterDimension
import DiskDet.PerimeterSampling
import DiskDet.Boundary
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Thickening

/-! Measurability of the infimum over full-mass Borel carriers in Proposition 4.3. -/

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace DiskDet.PerimeterDimension

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A countable cover with bounds on both the mesh and the Hausdorff cost. -/
private def smallCover (V : Set X) (d : ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ t : ℕ → Set X, V ⊆ ⋃ i, t i ∧ (∀ i, EMetric.diam (t i) ≤ r) ∧
    (∑' i, EMetric.diam (t i) ^ d) ≤ r

private theorem open_cover_of_null {E : Set X} {d : ℝ} (hd : 0 < d)
    (hE : μH[d] E = 0) {r : ℝ≥0} (hr : 0 < r) :
    ∃ O : Set X, IsOpen O ∧ E ⊆ O ∧ smallCover O d r := by
  let a : ℝ≥0 := r / 2
  have ha : (0 : ℝ≥0∞) < a := by dsimp [a]; positivity
  have har : (a : ℝ≥0∞) < r := ENNReal.coe_lt_coe.mpr (half_lt_self hr)
  have har' : (a : ℝ≥0∞) + a = r := by exact_mod_cast add_halves r
  have h := iSup₂_le_iff.mp ((Measure.hausdorffMeasure_apply d E).symm.trans hE).le
    (a : ℝ≥0∞) ha
  obtain ⟨t, hEt, ht, hcost⟩ := (by
    simpa only [iInf_lt_iff, exists_prop] using h.trans_lt ha :
    ∃ t : ℕ → Set X, E ⊆ ⋃ i, t i ∧ (∀ i, EMetric.diam (t i) ≤ a) ∧
      (∑' i, ⨆ _ : (t i).Nonempty, EMetric.diam (t i) ^ d) < a)
  have cost (i : ℕ) :
      (⨆ _ : (t i).Nonempty, EMetric.diam (t i) ^ d) = EMetric.diam (t i) ^ d := by
    by_cases hi : (t i).Nonempty
    · simp [hi]
    · simp [Set.not_nonempty_iff_eq_empty.mp hi, ENNReal.zero_rpow_of_pos hd]
  simp only [cost] at hcost
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable ha.ne' ℕ
  have enlarge (i : ℕ) : ∃ U : Set X, IsOpen U ∧ t i ⊆ U ∧ EMetric.diam U ≤ r ∧
      EMetric.diam U ^ d ≤ EMetric.diam (t i) ^ d + δ i := by
    let D := EMetric.diam (t i)
    have hD : D ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (ht i)
    have hlim : Tendsto (fun x : ℝ≥0 => D + 2 * (x : ℝ≥0∞)) (𝓝 0) (𝓝 D) := by
      simpa [two_mul] using (continuous_const.add (ENNReal.continuous_coe.add ENNReal.continuous_coe) :
        Continuous (fun x : ℝ≥0 => D + ((x : ℝ≥0∞) + x))).tendsto 0
    have h₁ := hlim.eventually_lt_const ((ht i).trans_lt har)
    have h₂ := ((ENNReal.continuous_rpow_const (y := d)).tendsto D |>.comp hlim).eventually_lt_const
      (ENNReal.lt_add_right (ENNReal.rpow_ne_top_of_nonneg hd.le hD) (ENNReal.coe_pos.mpr (hδ i)).ne')
    obtain ⟨x, hx, hxr, hxp⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ x : ℝ≥0 in 𝓝[>] 0, x ∈ Ioi 0)
      ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨Metric.thickening x (t i), Metric.isOpen_thickening,
      Metric.self_subset_thickening (by exact_mod_cast hx : (0:ℝ) < x) _, ?_, ?_⟩
    · exact (Metric.ediam_thickening_le x).trans hxr.le
    · exact (ENNReal.rpow_le_rpow (Metric.ediam_thickening_le x) hd.le).trans hxp.le
  choose U ho hsub hmesh hpow using enlarge
  refine ⟨⋃ i, U i, isOpen_iUnion ho, hEt.trans (iUnion_mono hsub), U, Subset.rfl, hmesh, ?_⟩
  calc
    _ ≤ ∑' i, (EMetric.diam (t i) ^ d + δ i) := ENNReal.tsum_le_tsum hpow
    _ = _ := ENNReal.tsum_add
    _ ≤ (a : ℝ≥0∞) + a := add_le_add hcost.le hδsum.le
    _ = _ := har'

variable [SecondCountableTopology X]

private def window (F : Finset (countableBasis X)) : Set X := ⋃ j ∈ F, (j : Set X)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem window_open (F : Finset (countableBasis X)) : IsOpen (window F) :=
  isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_of_mem_countableBasis j.property

private noncomputable def radius (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ n

private def hasNullCarrier (μ : ProbabilityMeasure X) (d : ℝ) : Prop :=
  ∃ E : Set X, MeasurableSet E ∧ μ.toMeasure Eᶜ = 0 ∧ μH[d] E = 0

private theorem nullCarrier_iff_windows (μ : ProbabilityMeasure X) {d : ℝ} (hd : 0 < d) :
    hasNullCarrier μ d ↔ ∀ n, ∃ F : Finset (countableBasis X),
      smallCover (window F) d (radius n) ∧ μ.toMeasure (window F)ᶜ ≤ radius n := by
  classical
  constructor
  · rintro ⟨E, _, hmass, hE⟩ n
    have hr : 0 < radius n := by unfold radius; positivity
    obtain ⟨O, hO, hEO, t, hOt, hmesh, hsum⟩ := open_cover_of_null hd hE hr
    have hfull : μ O = 1 := by
      apply ENNReal.coe_injective
      rw [μ.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_one,
        ← prob_compl_eq_zero_iff (hO.measurableSet)]
      exact measure_mono_null (compl_subset_compl.mpr hEO) hmass
    obtain ⟨T, hT, hm, hTO⟩ := μ.exists_lt_measure_biUnion_of_isOpen
      (S := countableBasis X) (fun U hU x hx => by
        obtain ⟨s, hs, hxs, hsU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hU
        exact ⟨s, hs, (isOpen_of_mem_countableBasis hs).mem_nhds hxs, hsU⟩)
      hO (r := 1 - radius n) (by rw [hfull]; exact tsub_lt_self zero_lt_one hr)
    let F : Finset (countableBasis X) := T.attach.image (fun j => ⟨j.1, hT j.1 j.2⟩)
    have hF : window F = ⋃ j ∈ T, j := by ext x; simp [window, F]; grind
    refine ⟨F, ⟨t, hF ▸ hTO.trans hOt, hmesh, hsum⟩, ?_⟩
    rw [prob_compl_eq_one_sub (window_open F).measurableSet, tsub_le_iff_right,
      ← μ.ennreal_coeFn_eq_coeFn_toMeasure, hF, ← ENNReal.coe_add, ← ENNReal.coe_one,
      ENNReal.coe_le_coe, add_comm]
    exact tsub_le_iff_right.mp hm.le
  · intro h
    choose F hcover hm using h
    choose t hFt hmesh hcost using hcover
    let S (k : ℕ) := ⋂ n ≥ k, window (F n)
    have hS (k : ℕ) : MeasurableSet (S k) :=
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (window_open _).measurableSet
    have hr : Tendsto (fun n => (radius n : ℝ≥0∞)) atTop (𝓝 0) := by
      simp only [radius, ENNReal.coe_pow, ENNReal.coe_inv_two]
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hn (k : ℕ) : μH[d] (S k) = 0 := by
      apply le_antisymm _ bot_le
      have h := Measure.hausdorffMeasure_le_liminf_tsum d (S k) _ hr t
        (Eventually.of_forall hmesh) ((eventually_ge_atTop k).mono (fun n hkn =>
          (iInter₂_subset n hkn).trans (hFt n)))
      exact h.trans ((liminf_le_liminf (Eventually.of_forall hcost)).trans_eq hr.liminf_eq)
    refine ⟨⋃ k, S k, MeasurableSet.iUnion hS, ?_, measure_iUnion_null hn⟩
    have hs : (∑' n, μ.toMeasure (window (F n))ᶜ) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hm)
      simp only [radius, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.tsum_geometric_two]
      norm_num
    filter_upwards [ae_eventually_notMem hs] with x hx
    obtain ⟨k, hk⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨k, mem_iInter₂.mpr fun n hkn => by simpa using hk n hkn⟩

private theorem measurable_nullCarrier {d : ℝ} (hd : 0 < d) :
    MeasurableSet {μ : ProbabilityMeasure X | hasNullCarrier μ d} := by
  simp only [nullCarrier_iff_windows _ hd, setOf_forall, setOf_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun F => ?_
  by_cases h : smallCover (window F) d (radius n)
  · simp only [h, true_and]
    exact measurableSet_le ((Measure.measurable_coe (window_open F).measurableSet.compl).comp
      measurable_subtype_coe) measurable_const
  · simp [h]

/-- The infimum over all full-mass Borel sets is measurable in a probability
measure on any second-countable metric space. The proof only uses covers,
so it also applies to measures with atoms. -/
theorem measurable_fullMassDimension :
    Measurable (fun μ : ProbabilityMeasure X => fullMassDimension μ.toMeasure) := by
  apply measurable_of_Iio
  intro b
  let s (q : ℚ) := Real.toNNReal q
  have crit (μ : ProbabilityMeasure X) :
      fullMassDimension μ.toMeasure < b ↔ ∃ q : ℚ, 0 < s q ∧ (s q : ℝ≥0∞) < b ∧
        hasNullCarrier μ (s q) := by
    constructor
    · intro h
      obtain ⟨E, hm, hfull, hdim⟩ := (by
        simpa only [fullMassDimension, iInf_lt_iff, exists_prop] using h :
        ∃ E : Set X, MeasurableSet E ∧ μ.toMeasure Eᶜ = 0 ∧ dimH E < b)
      obtain ⟨q, _, hless, hq⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hdim
      exact ⟨q, ENNReal.coe_pos.mp ((zero_le _).trans_lt hless), hq, E, hm, hfull,
        hausdorffMeasure_of_dimH_lt hless⟩
    · rintro ⟨q, _, hq, E, hm, hfull, hnull⟩
      have hE : fullMassDimension μ.toMeasure ≤ dimH E :=
        iInf_le_of_le E (iInf_le_of_le hm (iInf_le _ hfull))
      exact hE.trans_lt ((dimH_le_of_hausdorffMeasure_ne_top
        (hnull.trans_ne ENNReal.zero_ne_top)).trans_lt hq)
  change MeasurableSet {μ : ProbabilityMeasure X | fullMassDimension μ.toMeasure < b}
  simp only [crit, setOf_exists]
  apply MeasurableSet.iUnion
  intro q
  by_cases h : 0 < s q ∧ (s q : ℝ≥0∞) < b
  · simpa only [h.1, h.2, true_and] using measurable_nullCarrier (X := X) (d := s q)
      (by exact_mod_cast h.1)
  · simp only [← and_assoc, h, false_and, setOf_false, MeasurableSet.empty]

/-- A perimeter varying weakly continuously with the observed record has a
measurable full-mass Hausdorff dimension. -/
theorem measurable_fullMassDimension_of_continuous {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {ν : S → ProbabilityMeasure X}
    (hν : Continuous ν) : Measurable (fun s => fullMassDimension (ν s).toMeasure) :=
  measurable_fullMassDimension.comp (PerimeterSampling.measurable_perimeter hν)

/-- The dimension statistic is Borel measurable for the topology of weak
convergence of perimeter measures. -/
theorem weakBorel_measurable_fullMassDimension :
    @Measurable (ProbabilityMeasure X) ℝ≥0∞ (borel _) _
      (fun ν => fullMassDimension ν.toMeasure) := by
  letI : MeasurableSpace (ProbabilityMeasure X) := borel _
  letI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  exact measurable_fullMassDimension_of_continuous (ν := id) continuous_id

/-- Distinct almost-sure full-mass dimensions separate the two laws directly
on the space of perimeter measures. -/
theorem singular_of_fullMassDimension {P R : Measure (ProbabilityMeasure X)} {a b : ℝ≥0∞}
    (hab : a ≠ b) (hP : ∀ᵐ μ ∂P, fullMassDimension μ.toMeasure = a)
    (hR : ∀ᵐ μ ∂R, fullMassDimension μ.toMeasure = b) : P.MutuallySingular R := by
  refine ⟨_, (measurableSet_singleton b).preimage measurable_fullMassDimension, ?_, hR⟩
  rw [measure_eq_zero_iff_ae_notMem]
  exact hP.mono fun _ hx hy => hab (hx.symm.trans hy)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- On a countable cover of full mass for both measures, equivalence on each
piece suffices. This allows the densities on different arcs to have no common
upper or lower bound near the three marks. -/
theorem dimension_eq_of_local_equivalence (μ ν : Measure X) (s : ℕ → Set X)
    (hs : ∀ n, MeasurableSet (s n)) (hμ : ∀ᵐ x ∂μ, ∃ n, x ∈ s n)
    (hν : ∀ᵐ x ∂ν, ∃ n, x ∈ s n)
    (hac : ∀ n, μ.restrict (s n) ≪ ν.restrict (s n))
    (hca : ∀ n, ν.restrict (s n) ≪ μ.restrict (s n)) :
    fullMassDimension μ = fullMassDimension ν := by
  rw [dimension_of_countable_cover μ s hs hμ, dimension_of_countable_cover ν s hs hν]
  exact iSup_congr fun n => dimension_of_equivalent (hac n) (hca n)

/-- The equality criterion for observations retaining the perimeter as their
second coordinate. No inverse map recovering the harmonic record is required. -/
theorem retained_pair_eq_iff {B I Y : Type*}
    [MeasurableSpace B] [MeasurableSpace I] [MeasurableSpace Y]
    (P : ℝ → ProbabilityMeasure B) (noise : ProbabilityMeasure I)
    (perimeter : B → ProbabilityMeasure X) (hm : Measurable perimeter)
    (field : B × I → Y) (hf : Measurable field)
    (hdim : ∀ a < 25, ∀ᵐ x ∂(P a).toMeasure,
      fullMassDimension (perimeter x).toMeasure = ENNReal.ofReal (Boundary.carrierDimension a))
    (hcommon : ∀ a b : ℝ, 1 ≤ a → a < 25 → 1 ≤ b → b < 25 → P a = P b)
    {c d : ℝ} (hc : c < 25) (hd : d < 25) :
    (((P c).prod noise).toMeasure.map (fun p => (field p, perimeter p.1))) =
      (((P d).prod noise).toMeasure.map (fun p => (field p, perimeter p.1))) ↔
      c = d ∨ (1 ≤ c ∧ 1 ≤ d) := by
  let observe (p : B × I) := (field p, perimeter p.1)
  have ho : Measurable observe := hf.prodMk (hm.comp measurable_fst)
  let L (a : ℝ) := ((P a).prod noise).map ho.aemeasurable
  let D (y : Y × ProbabilityMeasure X) := (fullMassDimension y.2.toMeasure).toReal
  have hD : Measurable D := (measurable_fullMassDimension.comp measurable_snd).ennreal_toReal
  have hval (a : ℝ) (ha : a < 25) : ∀ᵐ y ∂(L a).toMeasure, D y = Boundary.carrierDimension a := by
    rw [show (L a).toMeasure = ((P a).toMeasure.prod noise.toMeasure).map observe from rfl,
      ae_map_iff ho.aemeasurable (measurableSet_eq_fun hD measurable_const)]
    apply (Measure.quasiMeasurePreserving_fst (ν := noise.toMeasure)).ae
      (p := fun x => (fullMassDimension (perimeter x).toMeasure).toReal = Boundary.carrierDimension a)
    filter_upwards [hdim a ha] with x hx
    rw [hx, ENNReal.toReal_ofReal (Boundary.carrierDimension_nonneg a)]
  have common (a b : ℝ) (ha : 1 ≤ a) (ha' : a < 25) (hb : 1 ≤ b) (hb' : b < 25) : L a = L b := by
    simp [L, hcommon a b ha ha' hb hb']
  exact (show (L c).toMeasure = (L d).toMeasure ↔ L c = L d from Subtype.ext_iff.symm).trans
    (Boundary.boundary_law_eq_iff L hD hval common hc hd)

end DiskDet.PerimeterDimension
