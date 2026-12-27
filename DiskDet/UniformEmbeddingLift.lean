import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! # From a uniform embedding to an equivariant boundary mark

The implication (ii) → (iii) in Theorem `thm:uniform`. We work directly with
orbit integrals, without requiring the choice of a measurable section.
The group acts on the right on fields. A second copy of the group is
sampled conditionally with density proportional to a positive field test.
-/

open MeasureTheory
open scoped ENNReal

namespace DiskDet.UniformEmbedding
noncomputable section

variable {W G D X : Type*} [MeasurableSpace W] [MeasurableSpace G]
  [MeasurableSpace D] [MeasurableSpace X]

/-- Orbit integral of a nonnegative field test. -/
def orbit (M : Measure G) (act : W → G → W) (f : W → ℝ≥0∞) (w : W) : ℝ≥0∞ :=
  ∫⁻ g, f (act w g) ∂M

/-- Integral definition of a uniform embedding. `repr` can be any choice of
representative. Only the induced orbit integrals must be measurable. -/
def Uniform (L : Measure W) (M : Measure G) (act : W → G → W)
    (δ : Measure D) (repr : D → W) : Prop :=
  ∀ f : W → ℝ≥0∞, Measurable f →
    Measurable (fun d => orbit M act f (repr d)) ∧
    (∫⁻ w, f w ∂L) = ∫⁻ d, orbit M act f (repr d) ∂δ

variable {M : Measure G} {L : Measure W} {act : W → G → W}
  {δ : Measure D} {repr : D → W} {f : W → ℝ≥0∞}

theorem measurable_orbit [SFinite M] (ha : Measurable (Function.uncurry act))
    (hf : Measurable f) : Measurable (orbit M act f) :=
  (show Measurable (Function.uncurry (fun w g => f (act w g))) from hf.comp ha).lintegral_prod_right

theorem orbit_invariant [Group G] (hleft : ∀ a : G, MeasurePreserving (fun b => a * b) M M)
    (ha : Measurable (Function.uncurry act))
    (hact : ∀ w a b, act (act w a) b = act w (a * b))
    (hf : Measurable f) (w : W) (a : G) : orbit M act f (act w a) = orbit M act f w := by
  have hm : Measurable (fun g => f (act w g)) :=
    hf.comp (ha.comp (measurable_const.prodMk measurable_id))
  unfold orbit
  simp_rw [hact]
  exact (hleft a).lintegral_comp hm

theorem orbit_ne_zero [NeZero M] (ha : Measurable (Function.uncurry act))
    (hf : Measurable f) (hp : ∀ w, 0 < f w) (w : W) : orbit M act f w ≠ 0 := by
  have hm : Measurable (fun g => f (act w g)) :=
    hf.comp (ha.comp (measurable_const.prodMk measurable_id))
  intro hz
  obtain ⟨g, hg⟩ := ((lintegral_eq_zero_iff hm).mp hz).exists
  exact (hp (act w g)).ne' hg

/-- Finite integral on fields gives a finite orbital integral almost surely
for the uniform law, including when Haar mass and disk mass are infinite. -/
theorem orbit_ae_finite [Group G] [SFinite M]
    (hleft : ∀ a : G, MeasurePreserving (fun b => a * b) M M)
    (ha : Measurable (Function.uncurry act))
    (hact : ∀ w a b, act (act w a) b = act w (a * b))
    (hU : Uniform L M act δ repr) (hf : Measurable f) (hi : (∫⁻ w, f w ∂L) ≠ ∞) :
    ∀ᵐ w ∂L, orbit M act f w ≠ ∞ := by
  obtain ⟨hm, he⟩ := hU f hf
  rw [he] at hi
  have htop := ae_lt_top hm hi
  let A := {w | ¬orbit M act f w ≠ ∞}
  have hA : MeasurableSet A := by
    unfold A
    simp only [not_not]
    exact (measurable_orbit ha hf) (measurableSet_singleton ∞)
  rw [ae_iff]
  change L A = 0
  rw [← lintegral_indicator_one hA,
    (hU _ (measurable_one.indicator hA)).2]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [htop] with d hd
  change (∫⁻ g, A.indicator (1 : W → ℝ≥0∞) (act (repr d) g) ∂M) = 0
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with g
  apply Set.indicator_of_notMem
  change ¬¬ orbit M act f (act (repr d) g) ≠ ∞
  rw [orbit_invariant hleft ha hact hf]
  exact not_not_intro hd.ne

/-- Conditional density of the auxiliary group element. -/
def likelihood (M : Measure G) (act : W → G → W) (f : W → ℝ≥0∞) (p : W × G) : ℝ≥0∞ :=
  f (act p.1 p.2) * (orbit M act f p.1)⁻¹

theorem measurable_likelihood [SFinite M] (ha : Measurable (Function.uncurry act))
    (hf : Measurable f) : Measurable (likelihood M act f) :=
  (hf.comp ha).mul (((measurable_orbit ha hf).comp measurable_fst).inv)

/-- The first marginal of the normalized auxiliary law is the field law. -/
theorem likelihood_marginal [SFinite M] [NeZero M]
    (ha : Measurable (Function.uncurry act)) (hf : Measurable f)
    (hp : ∀ w, 0 < f w) (hne : ∀ᵐ w ∂L, orbit M act f w ≠ ∞) :
    ((L.prod M).withDensity (likelihood M act f)).map Prod.fst = L := by
  ext s hs
  have hd := measurable_likelihood (M := M) ha hf
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    ← lintegral_indicator (measurable_fst hs),
    lintegral_prod _ (hd.indicator (measurable_fst hs)).aemeasurable,
    ← lintegral_indicator_one hs]
  apply lintegral_congr_ae
  filter_upwards [hne] with w hw
  by_cases hs' : w ∈ s
  · rw [Set.indicator_of_mem hs']
    have hmem (g : G) : (w, g) ∈ Prod.fst ⁻¹' s := hs'
    simp only [Set.indicator_of_mem (hmem _), likelihood, Pi.one_apply]
    have hm : Measurable (fun g => f (act w g)) :=
      hf.comp (ha.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_mul_const _ hm]
    exact ENNReal.mul_inv_cancel (orbit_ne_zero ha hf hp w) hw
  · have hn (g : G) : (w, g) ∉ Prod.fst ⁻¹' s := hs'
    simp only [Set.indicator_of_notMem (hn _), Set.indicator_of_notMem hs', lintegral_zero]

private theorem invariant_weight {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {T : Y → Y} (hT : MeasurePreserving T μ μ) {g : Y → ℝ≥0∞}
    (hg : Measurable g) (he : ∀ y, g (T y) = g y) :
    MeasurePreserving T (μ.withDensity g) (μ.withDensity g) := by
  refine ⟨hT.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, ← (hT.restrict_preimage hs).lintegral_comp hg]
  simp_rw [he]

/-- A measurable equivariant image of a preserved measure is preserved. -/
private theorem invariant_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {T : Y → Y} {S : Z → Z} {p : Y → Z}
    (hT : MeasurePreserving T μ μ) (hS : Measurable S) (hp : Measurable p)
    (hcomm : ∀ y, S (p y) = p (T y)) :
    MeasurePreserving S (μ.map p) (μ.map p) := by
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS hp, show S ∘ p = p ∘ T from funext hcomm,
    ← Measure.map_map hp hT.measurable, hT.map_eq]

/-- The one-mark implication (ii) → (iii) in `thm:uniform`. For a disk,
`mark g = g(1)` and `move a ξ = a⁻¹(ξ)`. The proof uses left translation
invariance, and requires no measurable section of the orbit quotient. -/
theorem uniform_to_one_mark [Group G] [SigmaFinite L] [SFinite M] [NeZero M]
    (hleft : ∀ a : G, MeasurePreserving (fun b => a * b) M M)
    (ha : Measurable (Function.uncurry act))
    (hact : ∀ w a b, act (act w a) b = act w (a * b))
    (hL : ∀ a, MeasurePreserving (fun w => act w a) L L)
    (hU : Uniform L M act δ repr)
    (mark : G → X) (hm : Measurable mark) (move : G → X → X)
    (hmv : ∀ a, Measurable (move a)) (he : ∀ a g, move a (mark g) = mark (a⁻¹ * g)) :
    ∃ J : Measure (W × X), J.map Prod.fst = L ∧
      ∀ a : G, MeasurePreserving (fun p : W × X => (act p.1 a, move a p.2)) J J := by
  obtain ⟨g, hg, hg', hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite L ENNReal.top_ne_zero
  let f := fun w => (g w : ℝ≥0∞)
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp hg'
  have hp : ∀ w, 0 < f w := fun w => ENNReal.coe_pos.mpr (hg w)
  have hne := orbit_ae_finite hleft ha hact hU hf hi.ne
  let ν := (L.prod M).withDensity (likelihood M act f)
  let p := fun y : W × G => (y.1, mark y.2)
  have hmp : Measurable p := measurable_fst.prodMk (hm.comp measurable_snd)
  refine ⟨ν.map p, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hmp]
    exact likelihood_marginal ha hf hp hne
  intro a
  have hT := (hL a).prod (hleft a⁻¹)
  have hl : ∀ y : W × G, likelihood M act f
      (Prod.map (fun w => act w a) (fun b => a⁻¹ * b) y) = likelihood M act f y := by
    intro y
    simp only [likelihood, Prod.map_fst, Prod.map_snd, hact, mul_inv_cancel_left,
      orbit_invariant hleft ha hact hf]
  exact invariant_map (invariant_weight hT (measurable_likelihood ha hf) hl)
    (((hL a).measurable.comp measurable_fst).prodMk ((hmv a).comp measurable_snd))
    hmp (fun y => Prod.ext rfl (he a y.2))

/-- Push a positive weighted field law to the disk space. The resulting
measure has density equal to the orbit integral with respect to the disk law. -/
theorem weighted_disk_eq (hU : Uniform L M act δ repr)
    (π : W → D) (hπ : Measurable π) (hq : ∀ d g, π (act (repr d) g) = d)
    (hf : Measurable f) :
    (L.withDensity f).map π = δ.withDensity (fun d => orbit M act f (repr d)) := by
  ext s hs
  rw [Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), withDensity_apply _ hs,
    ← lintegral_indicator (hπ hs), (hU _ (hf.indicator (hπ hs))).2,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro d
  by_cases hd : d ∈ s
  · rw [Set.indicator_of_mem hd]
    have he (g : G) : act (repr d) g ∈ π ⁻¹' s := by
      rw [Set.mem_preimage, hq]
      exact hd
    unfold orbit
    simp only [Set.indicator_of_mem (he _)]
  · rw [Set.indicator_of_notMem hd]
    have he (g : G) : act (repr d) g ∉ π ⁻¹' s := by
      rw [Set.mem_preimage, hq]
      exact hd
    unfold orbit
    simp only [Set.indicator_of_notMem (he _), lintegral_zero]

/-- Reconstruction of the disk measure by inverse orbit weighting. -/
theorem recover_disk_measure [NeZero M] (ha : Measurable (Function.uncurry act))
    (hU : Uniform L M act δ repr)
    (π : W → D) (hπ : Measurable π) (hq : ∀ d g, π (act (repr d) g) = d)
    (hf : Measurable f) (hp : ∀ w, 0 < f w) (hi : (∫⁻ w, f w ∂L) ≠ ∞) :
    ((L.withDensity f).map π).withDensity
      (fun d => (orbit M act f (repr d))⁻¹) = δ := by
  rw [weighted_disk_eq hU π hπ hq hf]
  obtain ⟨hm, he⟩ := hU f hf
  rw [he] at hi
  exact withDensity_inv_same hm (ae_of_all _ fun d => orbit_ne_zero ha hf hp (repr d))
    ((ae_lt_top hm hi).mono (fun _ h => h.ne))

/-- Any uniformly embedded disk law is uniquely specified by its field law.
This applies even if sigma-finiteness was not assumed on the quotient and
the two choices of representative differ by a disk-dependent group element. -/
theorem uniform_unique [Group G] [SigmaFinite L] [NeZero M]
    (hleft : ∀ a : G, MeasurePreserving (fun b => a * b) M M)
    (ha : Measurable (Function.uncurry act))
    (hact : ∀ w a b, act (act w a) b = act w (a * b))
    (hU : Uniform L M act δ repr)
    {δ' : Measure D} {repr' : D → W} (hU' : Uniform L M act δ' repr')
    (π : W → D) (hπ : Measurable π)
    (hq : ∀ d g, π (act (repr d) g) = d)
    (he : ∀ d, ∃ g, repr' d = act (repr d) g) :
    δ = δ' := by
  obtain ⟨g, hg, hg', hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite L ENNReal.top_ne_zero
  let f := fun w => (g w : ℝ≥0∞)
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp hg'
  have hp : ∀ w, 0 < f w := fun w => ENNReal.coe_pos.mpr (hg w)
  have hq' (d : D) (a : G) : π (act (repr' d) a) = d := by
    obtain ⟨b, hb⟩ := he d
    rw [hb, hact, hq]
  rw [← recover_disk_measure ha hU π hπ hq hf hp hi.ne,
    ← recover_disk_measure ha hU' π hπ hq' hf hp hi.ne]
  congr 1
  funext d
  obtain ⟨b, hb⟩ := he d
  rw [hb, orbit_invariant hleft ha hact hf]

/-- Sigma-finiteness on the quotient follows from sigma-finiteness of the
uniform field law. -/
theorem uniform_sigmaFinite [SigmaFinite L] [NeZero M]
    (ha : Measurable (Function.uncurry act)) (hU : Uniform L M act δ repr)
    (π : W → D) (hπ : Measurable π) (hq : ∀ d g, π (act (repr d) g) = d) :
    SigmaFinite δ := by
  obtain ⟨g, hg, hg', hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite L ENNReal.top_ne_zero
  let f := fun w => (g w : ℝ≥0∞)
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp hg'
  have hp : ∀ w, 0 < f w := fun w => ENNReal.coe_pos.mpr (hg w)
  haveI : IsFiniteMeasure (L.withDensity f) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hi
  rw [← recover_disk_measure ha hU π hπ hq hf hp hi.ne]
  exact SigmaFinite.withDensity_of_ne_top' (fun d =>
    ENNReal.inv_ne_top.mpr (orbit_ne_zero ha hf hp (repr d)))

end
end DiskDet.UniformEmbedding
