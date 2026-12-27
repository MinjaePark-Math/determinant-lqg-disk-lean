import DiskDet.DiskMixture

/-! # Theorem 1.5 specialized to the actual unmarked distribution and disk quotient

The two remaining inputs are written with the concrete fields. The
perimeter integral is the field marginal of Proposition 3.6, tested
only on the local negative Sobolev space.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

open UniformEmbedding
open scoped ENNReal
namespace Chart
variable (M : Measure Chart) [M.IsHaarMeasure]

theorem average_disk (B : SmoothBasis) (ρ : Ensemble) (p β L : ℝ)
    {f : H0 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, orbit M change f (sectionField d) ∂orbitLaw B ρ p β L) =
      ∫⁻ g, ∫⁻ x, f (change x.1 g) ∂(qDisk B ρ p β L.toNNReal).toMeasure ∂M := by
  rw [orbitLaw,lintegral_map (measurable_disk_integral M hf) (measurable_forget.comp measurable_fst)]
  simp only [Function.comp_apply,orbit_eq M hf]
  unfold orbit
  apply lintegral_lintegral_swap
  let A : DiskPair × Chart → H0 × Chart := fun x => (x.1.1,x.2)
  have hA : Measurable A := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change AEMeasurable (f ∘ Function.uncurry change ∘ A) _
  exact (hf.comp (measurable_change.comp hA)).aemeasurable

def FieldMarginal (B : SmoothBasis) (ρ : Ensemble) (p q β C : ℝ) : Prop :=
  ∀ F : LocalDual → ℝ≥0∞, Measurable F →
    (∫⁻ w, F (localCode w) ∂diskLaw B p q) =
      ∫⁻ L, ∫⁻ g, ∫⁻ x, F (localCode (change x.1 g))
        ∂(qDisk B ρ p β L.toNNReal).toMeasure ∂M ∂perimeterLaw C (1 + 2*q/β)

theorem formula (B : SmoothBasis) (ρ : Ensemble) {p q β C : ℝ}
    (hf : FieldMarginal M B ρ p q β C) :
    PerimeterFormula (diskLaw B p q) M change sectionField (orbitLaw B ρ p β) q β C := by
  intro f hm
  obtain ⟨F,hF,he⟩ := local_tests hm
  refine ⟨measurable_disk_integral M hm,?_⟩
  have h := hf F hF
  simp_rw [he] at h
  simp_rw [average_disk M B ρ p β _ hm]
  exact h

def mixture (B : SmoothBasis) (ρ : Ensemble) (p β C : ℝ) : Measure Disk :=
  (perimeterLaw C (2 + 4 / β ^ 2)).bind (orbitLaw B ρ p β)

theorem mixture_unique (B : SmoothBasis) (ρ : Ensemble) {p q β C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < β) (he : q = 2 / β + β / 2)
    (hf : FieldMarginal M B ρ p q β C) :
    SigmaFinite (mixture B ρ p β C) ∧
    Uniform (diskLaw B p q) M change (mixture B ρ p β C) sectionField ∧
    ∀ δ, Uniform (diskLaw B p q) M change δ sectionField → δ = mixture B ρ p β C := by
  letI := disk_sigma B hp hq
  have hu := (formula M B ρ hf).uniform (measurable_orbitLaw B ρ p β) hb he
  exact ⟨uniform_sigmaFinite measurable_change hu forget measurable_forget forget_orbit,
    hu,fun _ h => disk_unique M B hp hq h hu⟩

theorem disk_criterion (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m : Measure Boundary) [IsProbabilityMeasure m]
    (hc : ∀ a : ℝ, 0 < a → a < 2 → FullSupportChaos (positive B p q) m (radial B q) a)
    (ρ : ℝ → Ensemble)
    (hf : ∀ β : ℝ, 0 < β → β ≤ 2 → q = 2 / β + β / 2 →
      ∃ C : ℝ, 0 < C ∧ FieldMarginal M B (ρ β) p q β C) :
    (2 ≤ q ↔ Embedded (diskLaw B p q) M change sectionField) ∧
    (2 ≤ q ↔ Marked (diskLaw B p q) change move) := by
  have h1 : 2 ≤ q → Embedded (diskLaw B p q) M change sectionField := by
    intro h
    obtain ⟨β,⟨hb,hb',he⟩,_⟩ := (beta_unique_iff q).mpr h
    obtain ⟨C,_,hF⟩ := hf β hb hb' he
    obtain ⟨hs,hu,_⟩ := mixture_unique M B (ρ β) hp hq hb he hF
    exact ⟨_,hs,hu⟩
  have h2 := embedding_to_mark M B hp hq
  have h3 := marked_charge B hp hq hc
  exact ⟨⟨h1,h3 ∘ h2⟩,⟨h2 ∘ h1,h3⟩⟩

end Chart
end DiskDet.Sobolev

