import Mathlib.MeasureTheory.SetAlgebra
import DiskDet.UniformEmbedding
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # Obstruction to retaining the source boundary

The singularity argument in Proposition `prop:unmodified-boundary`. An
independent atomless real shift is enough. The limiting law is assumed
absolutely continuous with respect to its randomly shifted law.
-/

open MeasureTheory
open scoped ENNReal

namespace DiskDet.UnmodifiedBoundary
noncomputable section

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {f : Z → ℝ} {s t a b : ℝ} {ν μ ρ : Measure Z}

/-- Exponential tilt by a continuous statistic. The additive constant in the
exponent allows any positive normalization, including conditioning on unit mass. -/
def Tilt (f : Z → ℝ) (a : ℝ) (μ ν : Measure Z) : Prop :=
  ∃ c : ℝ, ν = μ.withDensity (fun z => ENNReal.ofReal (Real.exp (c + a * f z)))

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem density_cont (hf : Continuous f) (c a : ℝ) :
    Continuous (fun z => ENNReal.ofReal (Real.exp (c + a * f z))) :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

theorem Tilt.symm (h : Tilt f a μ ν) (hf : Continuous f) : Tilt f (-a) ν μ := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨-c, ?_⟩
  have hi (z : Z) : ENNReal.ofReal (Real.exp (-c + -a * f z)) =
      (ENNReal.ofReal (Real.exp (c + a * f z)))⁻¹ := by
    rw [show -c + -a * f z = -(c + a * f z) by ring,
      Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  simp_rw [hi]
  exact (withDensity_inv_same (density_cont hf c a).measurable
    (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)).symm

theorem Tilt.trans (h : Tilt f a μ ν) (h' : Tilt f b ν ρ)
    (hf : Continuous f) : Tilt f (a + b) μ ρ := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := h'
  refine ⟨c + d, ?_⟩
  rw [← withDensity_mul _ (density_cont hf c a).measurable (density_cont hf d b).measurable]
  congr 1
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

/-- Full support turns equality of the two tilted measures into pointwise
equality of continuous densities. Two different values of the statistic
then identify the parameter despite the unknown normalization. -/
theorem Tilt.param_eq [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (h : Tilt f a μ ν) (h' : Tilt f b μ ν) (hf : Continuous f)
    (hn : ∃ z w, f z ≠ f w) : a = b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  have ha := density_cont hf c a
  have hb := density_cont hf d b
  have hx := (withDensity_eq_iff_of_sigmaFinite ha.measurable.aemeasurable
    hb.measurable.aemeasurable).mp (hc.symm.trans hd)
  have he := Measure.eq_of_ae_eq hx ha hb
  have ht (z : Z) : c + a * f z = d + b * f z :=
    Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
      (Real.exp_pos _).le).mp (congr_fun he z))
  obtain ⟨z, w, hn⟩ := hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a - b) * (f z - f w) = 0 by
    linear_combination ht z - ht w)).resolve_right (sub_ne_zero.mpr hn))

/-- Only one shift can bring the retained boundary into agreement with
the target reconstruction. -/
theorem exceptional_subsingleton [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (hf : Continuous f) (hn : ∃ z w, f z ≠ f w) (hab : a ≠ b) (ν : Measure Z) :
    {t : ℝ | Tilt f ((b - a) * t) μ ν}.Subsingleton := by
  intro t ht u hu
  exact mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (Tilt.param_eq ht hu hf hn)

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- The graph event has probability zero under the retained boundary law.
Both transformation rules are needed only almost everywhere for the
product with the independent random shift. -/
theorem off_graph (hf : Continuous f) (hn : ∃ z w, f z ≠ f w) (hab : a ≠ b)
    (τ : Measure ℝ) [SFinite τ] [NoAtoms τ]
    (ν R : Ω → Measure Z) (hm : MeasurableSet {p | ν p = R p})
    (hfull : ∀ᵐ p ∂P, SigmaFinite (R p) ∧ (R p).IsOpenPosMeasure)
    (T : Ω × ℝ → Ω) (ht : Measurable T) (hac : P ≪ (P.prod τ).map T)
    (hν : ∀ᵐ p ∂P.prod τ, Tilt f (a * p.2) (ν p.1) (ν (T p)))
    (hR : ∀ᵐ p ∂P.prod τ, Tilt f (b * p.2) (R p.1) (R (T p))) :
    ∀ᵐ p ∂P, ν p ≠ R p := by
  apply hac.ae_le
  apply (ae_map_iff ht.aemeasurable hm.compl).mpr
  apply (Measure.ae_prod_iff_ae_ae (ht hm.compl)).mpr
  filter_upwards [hfull, Measure.ae_ae_of_ae_prod hν, Measure.ae_ae_of_ae_prod hR]
    with p hp hν' hR'
  letI : SigmaFinite (R p) := hp.1
  letI : (R p).IsOpenPosMeasure := hp.2
  have he : ∀ᵐ t ∂τ, ¬ Tilt f ((b - a) * t) (R p) (ν p) := by
    rw [ae_iff]
    simpa only [not_not] using (exceptional_subsingleton (μ := R p) hf hn hab (ν p)).measure_zero τ
  filter_upwards [hν', hR', he] with t h1 h2 h3
  intro h
  apply h3
  change ν (T (p,t)) = R (T (p,t)) at h
  rw [h] at h1
  rw [sub_mul, sub_eq_add_neg]
  exact h2.trans (h1.symm hf) hf

variable {H : Type*} [MeasurableSpace H]

omit [TopologicalSpace Z] [BorelSpace Z] in
/-- Equal first marginals and target reconstruction give a deterministic
map from the limiting pair to the target pair by replacing the boundary. -/
theorem replace_boundary {P Q : Measure (H × Measure Z)} (R : H → Measure Z)
    (hR : Measurable R) (hf : P.map Prod.fst = Q.map Prod.fst)
    (hQ : ∀ᵐ p ∂Q, p.2 = R p.1) :
    MeasurePreserving (fun p : H × Measure Z => (p.1, R p.1)) P Q := by
  have hm : Measurable (fun h : H => (h, R h)) := measurable_id.prodMk hR
  refine ⟨hm.comp measurable_fst, ?_⟩
  change P.map ((fun h => (h, R h)) ∘ Prod.fst) = Q
  rw [← Measure.map_map hm measurable_fst, hf, Measure.map_map hm measurable_fst]
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := Q))
  filter_upwards [hQ] with p hp
  exact Prod.ext rfl hp.symm

/-- Singularity for any joint subsequential limit with the target field
marginal. The source and target shifts act identically on fields, but
tilt the boundary at different speeds. The target equivariance of the
recovered record follows from the forward absolute continuity on `Q`. -/
theorem singular_of_common_field {P Q : Measure (H × Measure Z)} [SFinite P]
    (hf : Continuous f) (hn : ∃ z w, f z ≠ f w) (hab : a ≠ b)
    (τ : Measure ℝ) [SFinite τ] [NoAtoms τ]
    (R : H → Measure Z) (hR : Measurable R)
    (hm : MeasurableSet {p : H × Measure Z | p.2 = R p.1})
    (hfield : P.map Prod.fst = Q.map Prod.fst)
    (hQ : ∀ᵐ p ∂Q, p.2 = R p.1)
    (hfull : ∀ᵐ p ∂Q, SigmaFinite p.2 ∧ p.2.IsOpenPosMeasure)
    (T U : (H × Measure Z) × ℝ → H × Measure Z)
    (ht : Measurable T) (hu : Measurable U)
    (hfst : ∀ p t, (U ((p.1, R p.1),t)).1 = (T (p,t)).1)
    (hac : P ≪ (P.prod τ).map T) (hqa : (Q.prod τ).map U ≪ Q)
    (hν : ∀ᵐ p ∂P.prod τ, Tilt f (a * p.2) p.1.2 (T p).2)
    (hμ : ∀ᵐ p ∂Q.prod τ, Tilt f (b * p.2) p.1.2 (U p).2) :
    P.MutuallySingular Q := by
  have hd := replace_boundary R hR hfield hQ
  have hd' := hd.prod (MeasurePreserving.id τ)
  have hf' : ∀ᵐ p ∂P, SigmaFinite (R p.1) ∧ (R p.1).IsOpenPosMeasure :=
    hd.quasiMeasurePreserving.ae hfull
  have hrec : ∀ᵐ p ∂Q.prod τ, (U p).2 = R (U p).1 :=
    (ae_map_iff hu.aemeasurable hm).mp (hqa.ae_le hQ)
  have htR : ∀ᵐ p ∂P.prod τ, Tilt f (b * p.2) (R p.1.1) (R (T p).1) := by
    filter_upwards [hd'.quasiMeasurePreserving.ae (hμ.and hrec)] with p hp
    obtain ⟨h1, h2⟩ := hp
    change Tilt f (b * p.2) (R p.1.1) (U ((p.1.1, R p.1.1), p.2)).2 at h1
    change (U ((p.1.1, R p.1.1), p.2)).2 = R (U ((p.1.1, R p.1.1), p.2)).1 at h2
    rw [h2, hfst] at h1
    exact h1
  have he := off_graph hf hn hab τ Prod.snd (fun p => R p.1) hm hf' T ht hac hν htR
  refine ⟨_, hm, ?_, ?_⟩
  · rw [ae_iff] at he
    simpa only [Ne, not_not] using he
  · exact ae_iff.mp hQ

/-- Singularity survives adding the independent Dirichlet part whenever
a common measurable map recovers the harmonic field and the length record. -/
theorem recover_singular {X : Type*} [MeasurableSpace X] {P Q : Measure Ω}
    {π : Ω → X} (hπ : Measurable π) (h : (P.map π).MutuallySingular (Q.map π)) :
    P.MutuallySingular Q := by
  obtain ⟨A, hm, h1, h2⟩ := h
  rw [Measure.map_apply hπ hm] at h1
  rw [Measure.map_apply hπ hm.compl] at h2
  exact ⟨π ⁻¹' A, hπ hm, h1, h2⟩

/-- The statistic in the paper is nonconstant on the actual boundary. -/
def horizontal (z : UniformEmbedding.Boundary) : ℝ := z.val.re

theorem continuous_horizontal : Continuous horizontal :=
  Complex.continuous_re.comp continuous_subtype_val

theorem horizontal_nonconstant : ∃ z w, horizontal z ≠ horizontal w := by
  refine ⟨⟨1, norm_one⟩, ⟨-1, by simp⟩, ?_⟩
  norm_num [horizontal]

theorem different_speeds {β₀ β₁ : ℝ} (h₀ : 0 < β₀) (h₁ : 0 < β₁) (h : β₀ ≠ β₁) :
    1 + β₀ ^ 2 / 4 ≠ 1 + β₁ ^ 2 / 4 := by
  intro he
  exact h (sub_eq_zero.mp ((mul_eq_zero.mp
    (show (β₀ - β₁) * (β₀ + β₁) = 0 by nlinarith)).resolve_right (by positivity)))

open MeasurableSpace in
omit [TopologicalSpace Z] [BorelSpace Z] in
/-- The separating graph is measurable on the space of *all* measures
when the reconstruction has finite mass. -/
theorem measurable_graph [CountablyGenerated Z] (R : H → Measure Z) (hR : Measurable R)
    (hfin : ∀ h, IsFiniteMeasure (R h)) :
    MeasurableSet {p : H × Measure Z | p.2 = R p.1} := by
  let C := generateSetAlgebra (countableGeneratingSet Z)
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hg : generateFrom C = ‹MeasurableSpace Z› := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem C := fun _ h₁ _ h₂ _ => hC.inter_mem h₁ h₂
  have he : {p : H × Measure Z | p.2 = R p.1} =
      ⋂ s ∈ C, {p : H × Measure Z | R p.1 s = p.2 s} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hp s _
      rw [hp]
    · intro hp
      haveI := hfin p.1
      exact (Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
        hg.symm hpi (Set.iUnion_const Set.univ) (fun _ => hC.univ_mem)
        (fun _ => measure_ne_top _ _) hp).symm
  rw [he]
  apply MeasurableSet.biInter hc
  intro s hs
  have hm : MeasurableSet[generateFrom C] s := measurableSet_generateFrom hs
  rw [hg] at hm
  have h1 : Measurable (fun p : H × Measure Z => R p.1 s) :=
    (Measure.measurable_coe hm).comp (hR.comp measurable_fst)
  have h2 : Measurable (fun p : H × Measure Z => p.2 s) :=
    (Measure.measurable_coe hm).comp measurable_snd
  have hh := (measurableSet_le h1 h2).inter (measurableSet_le h2 h1)
  convert hh using 1
  ext p
  exact le_antisymm_iff

end
end DiskDet.UnmodifiedBoundary
