import DiskDet.CircleBase
import DiskDet.DiskCriterion

/-! # The disk criterion with a nontrivial subsequential Fourier limit -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

/-- No support, tail independence, or prescribed distribution of the limit
is assumed. The approximations here use normalized Haar measure. -/
def NonzeroLimit (a : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (hr : ∀ k, 0 < r k ∧ r k < 1) (C : (ℕ → ℝ) → FiniteMeasure Boundary),
    Tendsto r atTop (𝓝 1) ∧ Measurable (fun x => (C x : Measure Boundary)) ∧
    (∀ᵐ x ∂Pstd, Tendsto (fun k => radialMeasure arcLaw a (hr k).1 (hr k).2 x)
      atTop (𝓝 (C x))) ∧ 0 < (Pstd) {x | (C x : Measure Boundary) univ ≠ 0}

theorem NonzeroLimit.support {a : ℝ} (h : NonzeroLimit a) :
    FullSupportChaos Pstd arcLaw fourier a := by
  obtain ⟨r,hr,C,ht,hm,hl,hp⟩ := h
  refine ⟨_,r,fun k => radialMeasure arcLaw a (hr k).1 (hr k).2,C,
    time_tendsto hr ht,fun k => ?_,fun _ _ => rfl,hl,
    fourier_support hr arc_rotation hm hl hp⟩
  obtain ⟨h1,h2⟩ := time_spec (hr k).1 (hr k).2
  exact ⟨h1,(hr k).1,(hr k).2,h2⟩

theorem marked_from_limit (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ a : ℝ, 0 < a → a < 2 → NonzeroLimit a)
    (hmark : Marked (diskLaw B p q) change move) : 2 ≤ q :=
  marked_from_fourier B hp hq (m := arcLaw) (fun a h h' => (hc a h h').support) hmark

variable (M : Measure Chart) [M.IsHaarMeasure]

theorem fourier_criterion (B : SmoothBasis) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : ∀ a : ℝ, 0 < a → a < 2 → NonzeroLimit a)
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
  have h3 := marked_from_limit B hp hq hc
  exact ⟨⟨h1,h3 ∘ h2⟩,⟨h2 ∘ h1,h3⟩⟩

end Chart
end DiskDet.Sobolev

