import DiskDet.KernelShift

/-! # A normalized three-marked radial law and its exact translation formula -/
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

namespace Barrier

namespace Shift

open ModeChange ModeChange.Subcritical
open ModeChange.TranslationTail (poly continuous_poly)

def law (q a : ℝ) (C : (ℕ → ℝ) → FiniteMeasure Boundary)
    (hm : Measurable (fun x => (C x : Measure Boundary))) :=
  (KernelLength.data (insertedKernel q a C hm)).law q a (4/a^2 - 2)

theorem positive_perimeter {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    ∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤ := by
  have hfin := Insert.finite_raw (Complex.isPrimitiveRoot_exp 3 (by decide)) ha ha' hs hm hl
  filter_upwards [hfin,hf,no_atoms_of_weak_limit ha ha' hs hl] with x h₀ hx hna
  have h := Insert.length_properties a (C x) hx h₀
  exact ⟨h.1,h.2.1⟩

theorem law_formula {q a : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (hf : ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ) :
    IsProbabilityMeasure (law q a C hm) ∧
    TranslationTail.Formula (law q a C hm) ζ q (speed q a) (4/a^2 - 2) := by
  have ha' : a < 2 := by nlinarith
  exact radial_translation hq hζ hs hm hl (positive_perimeter ha ha' hs hm hl hf)
    (Insert.moment_integrable ha hlo hhi hm (intensity ha ha' hs hm hl))

theorem radial_law_exists {a : ℝ} (ha : 0 < a) (hlo : 4/3 ≤ a^2) (hhi : a^2 ≤ 2) :
    ∃ (C : (ℕ → ℝ) → FiniteMeasure Boundary)
      (hm : Measurable (fun x => (C x : Measure Boundary))),
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      (∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) ∧
      Integrable (Insert.moment a C) Pstd ∧
      ∀ q : ℝ, 0 < q → ∀ ζ : ℂ, IsPrimitiveRoot ζ 3 →
        IsProbabilityMeasure (law q a C hm) ∧
        TranslationTail.Formula (law q a C hm) ζ q (speed q a) (4/a^2 - 2) := by
  have ha' : a < 2 := by nlinarith
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  refine ⟨C,hm,?_,positive_perimeter ha ha' hs.tendsto_atTop hm hl hf,
    Insert.moment_integrable ha hlo hhi hm (intensity ha ha' hs.tendsto_atTop hm hl),
    fun q hq ζ hζ => law_formula hq ha hlo hhi hζ hs.tendsto_atTop hm hl hf⟩
  intro r hr ht
  exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl (fun i => ⟨r i,hr i⟩) ht

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

