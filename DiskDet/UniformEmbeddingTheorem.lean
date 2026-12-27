import DiskDet.ModeChangeParameters
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import DiskDet.UniformEmbedding
import DiskDet.UniformEmbeddingLift

/-! # Uniform embedding criterion

This file combines the two implications proved for a general disk action.
The converse uses the uniform embedding formula as a separate input.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace DiskDet.UniformEmbedding
noncomputable section

variable {W G D : Type*} [MeasurableSpace W] [MeasurableSpace G] [MeasurableSpace D]
  {L P : Measure W} {q : ℝ} {act : W → G → W} {move : G → Boundary → Boundary}

/-- Pull a radial chaos subsequence back by any probability-preserving map.
No independence of the added information is required. -/
theorem FullSupportChaos.pullback {Ω : Type*} [MeasurableSpace Ω] {P' : Measure Ω}
    {m : Measure Boundary} {H : ℝ → W → Boundary → ℝ} {a : ℝ}
    (h : FullSupportChaos P m H a) {p : Ω → W} (hp : MeasurePreserving p P' P) :
    FullSupportChaos P' m (fun r ω => H r (p ω)) a := by
  obtain ⟨s, r, ν, μ, hs, hr, hd, ht, hfull⟩ := h
  exact ⟨s, r, fun n ω => ν n (p ω), fun ω => μ (p ω), hs, hr,
    fun n ω => hd n (p ω), hp.quasiMeasurePreserving.ae ht, hp.quasiMeasurePreserving.ae hfull⟩

/-- An invariant measure with a single boundary mark. -/
def Marked (L : Measure W) (act : W → G → W) (move : G → Boundary → Boundary) : Prop :=
  ∃ J : Measure (W × Boundary), J.map Prod.fst = L ∧
    ∀ a, MeasurePreserving (fun p : W × Boundary => (act p.1 a, move a p.2)) J J

/-- A sigma-finite disk law whose uniform embedding is `L`. -/
def Embedded (L : Measure W) (M : Measure G) (act : W → G → W) (repr : D → W) : Prop :=
  ∃ δ : Measure D, SigmaFinite δ ∧ Uniform L M act δ repr

/-- A measurable disk action and the field-specific inputs of the
necessity proof. These data are all about the unmarked law and deterministic
automorphisms. In particular, they do not assert that a mark exists. -/
structure RadialData (L : Measure W) (q : ℝ) (act : W → G → W)
    (move : G → Boundary → Boundary) where
  qpos : 0 < q
  m : Measure Boundary
  prob_m : IsProbabilityMeasure m
  c : W → ℝ
  mc : Measurable c
  k : ℝ≥0∞
  P : Measure W
  prob : IsProbabilityMeasure P
  restr : P = k • L.restrict {w | 0 < c w}
  H : ℝ → W → Boundary → ℝ
  meas : ∀ r, 0 < r → r < 1 → Measurable (Function.uncurry (H r))
  gauss : ∀ r s, 0 < r → r < 1 → 1 - r ^ 2 = Real.exp (-s) → ∀ z,
    P.map (fun w => H r w z) = ProbabilityTheory.gaussianReal 0 (2 * s).toNNReal
  chaos : ∀ a, 0 < a → a < 2 → FullSupportChaos P m H a
  rotation : ∀ u : ℂ, ‖u‖ = 1 → ∃ g, (∀ᵐ w ∂L, c (act w g) = c w) ∧
    ∀ x : Boundary, (move g x).val = u * x.val
  translation : ∀ r s, 0 < r → r < 1 → 1 - r ^ 2 = Real.exp (-s) → ∀ z : Boundary,
    ∃ g, (∀ᵐ w ∂L, c (act w g) = c w + H r w z / q - s) ∧
      ∀ x : Boundary, diskMap (↑r * z.val) (move g x).val = x.val

omit [MeasurableSpace G] in
/-- The implication (iii) → (i), with the GFF and circle chaos inputs
stated entirely on the unmarked field law. -/
theorem Marked.charge_ge_two (h : Marked L act move) (R : RadialData L q act move) :
    2 ≤ q := by
  obtain ⟨J, hJ, hpres⟩ := h
  have hp : MeasurePreserving Prod.fst J L := ⟨measurable_fst, hJ⟩
  have hm : MeasurableSet {w | 0 < R.c w} := measurableSet_lt measurable_const R.mc
  let P' := R.k • J.restrict {p | 0 < R.c p.1}
  have hp' : MeasurePreserving Prod.fst P' R.P := by
    rw [R.restr]
    exact (hp.restrict_preimage hm).smul_measure R.k
  haveI : IsProbabilityMeasure R.m := R.prob_m
  haveI : IsProbabilityMeasure P' := by
    constructor
    have h1 := R.prob.measure_univ
    rw [← hp'.map_eq, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1
  refine boundary_charge_ge_two (P := P') R.m Prod.snd measurable_snd J R.k
    (fun p => R.c p.1) (R.mc.comp measurable_fst) rfl R.qpos (fun r p => R.H r p.1)
    ?_ ?_ (fun a ha ha' => (R.chaos a ha ha').pullback hp') ?_ ?_
  · intro r hr hr'
    exact (R.meas r hr hr').comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · intro r s hr hr' hsr z
    have hH : Measurable (fun w => R.H r w z) :=
      (R.meas r hr hr').comp (measurable_id.prodMk measurable_const)
    rw [← R.gauss r s hr hr' hsr z, ← hp'.map_eq, Measure.map_map hH measurable_fst]
    rfl
  · intro u hu
    obtain ⟨g, hc, hx⟩ := R.rotation u hu
    exact ⟨_, hpres g, hp.quasiMeasurePreserving.ae hc, ae_of_all _ fun p => hx p.2⟩
  · intro r s hr hr' hsr z
    obtain ⟨g, hc, hx⟩ := R.translation r s hr hr' hsr z
    exact ⟨_, hpres g, hp.quasiMeasurePreserving.ae hc, ae_of_all _ fun p => hx p.2⟩

/-- Equation `eq:beta` including selection of the root on the physical branch. -/
theorem beta_unique_iff (q : ℝ) :
    (∃! b : ℝ, 0 < b ∧ b ≤ 2 ∧ q = 2 / b + b / 2) ↔ 2 ≤ q := by
  simpa only [Set.mem_Ioc, ModeChange.boundaryCharge, and_assoc, eq_comm] using
    ModeChange.beta_iff q

theorem perimeter_exponent {b : ℝ} (hb : 0 < b) (he : q = 2 / b + b / 2) :
    1 + 2 * q / b = 2 + 4 / b ^ 2 := by
  rw [he]
  field_simp
  ring

/-- Positive perimeters with density `C L^(-p)` against Lebesgue measure. -/
def perimeterLaw (C p : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity
    (fun ℓ => ENNReal.ofReal (C * ℓ ^ (-p)))

/-- The field marginal of Proposition `prop:uniform-embedding`, with the
law `K ℓ` of a disk of perimeter `ℓ` given on the quotient. -/
def PerimeterFormula (L : Measure W) (M : Measure G) (act : W → G → W)
    (repr : D → W) (K : ℝ → Measure D) (q b C : ℝ) : Prop :=
  ∀ f : W → ℝ≥0∞, Measurable f →
    Measurable (fun d => orbit M act f (repr d)) ∧
    (∫⁻ w, f w ∂L) = ∫⁻ ℓ, ∫⁻ d, orbit M act f (repr d) ∂K ℓ
      ∂perimeterLaw C (1 + 2 * q / b)

/-- Recover the unmarked mixture, including the claimed power of the
perimeter in `thm:uniform`. -/
theorem PerimeterFormula.uniform {M : Measure G} {repr : D → W}
    {K : ℝ → Measure D} {b C : ℝ} (h : PerimeterFormula L M act repr K q b C)
    (hm : Measurable K) (hb : 0 < b) (he : q = 2 / b + b / 2) :
    Uniform L M act ((perimeterLaw C (2 + 4 / b ^ 2)).bind K) repr := by
  intro f hf
  obtain ⟨hD, hF⟩ := h f hf
  refine ⟨hD, ?_⟩
  rw [Measure.lintegral_bind hm.aemeasurable hD.aemeasurable, hF, perimeter_exponent hb he]

/-- Conditional uniform embedding criterion. The sufficiency input is the
field-marginal perimeter formula, with its original exponent and a measurable
family of disk laws. Necessity uses only the unmarked radial inputs. -/
theorem uniform_criterion [Group G] [SigmaFinite L] {M : Measure G} [SFinite M] [NeZero M]
    (R : RadialData L q act move)
    (hleft : ∀ a : G, MeasurePreserving (fun b => a * b) M M)
    (ha : Measurable (Function.uncurry act))
    (hact : ∀ w a b, act (act w a) b = act w (a * b))
    (hL : ∀ a, MeasurePreserving (fun w => act w a) L L)
    (mark : G → Boundary) (hm : Measurable mark)
    (hmv : ∀ a, Measurable (move a)) (he : ∀ a g, move a (mark g) = mark (a⁻¹ * g))
    (repr : D → W) (π : W → D) (hπ : Measurable π)
    (hq : ∀ d g, π (act (repr d) g) = d)
    (hformula : ∀ b : ℝ, 0 < b → b ≤ 2 → q = 2 / b + b / 2 →
      ∃ (K : ℝ → Measure D) (C : ℝ), Measurable K ∧ 0 < C ∧
        PerimeterFormula L M act repr K q b C) :
    (2 ≤ q ↔ Embedded L M act repr) ∧ (2 ≤ q ↔ Marked L act move) := by
  have h1 : 2 ≤ q → Embedded L M act repr := by
    intro ht
    obtain ⟨b, ⟨hb, hb', hβ⟩, _⟩ := (beta_unique_iff q).mpr ht
    obtain ⟨K, C, hK, _, hF⟩ := hformula b hb hb' hβ
    have hU := hF.uniform hK hb hβ
    exact ⟨_, uniform_sigmaFinite ha hU π hπ hq, hU⟩
  have h2 : Embedded L M act repr → Marked L act move := by
    rintro ⟨δ, _, hU⟩
    exact uniform_to_one_mark hleft ha hact hL hU mark hm move hmv he
  have h3 : Marked L act move → 2 ≤ q := fun h => h.charge_ge_two R
  exact ⟨⟨h1, h3 ∘ h2⟩, ⟨h2 ∘ h1, h3⟩⟩

end
end DiskDet.UniformEmbedding
