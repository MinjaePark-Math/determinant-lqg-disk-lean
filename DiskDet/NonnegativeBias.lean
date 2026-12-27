import DiskDet.StarMoment

/-! # The radial translation formula throughout the nonnegative bias range -/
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

theorem nonnegative_bias {a : ℝ} (ha : 0 < a) (hhi : a^2 ≤ 2) :
    ∃ (C : (ℕ → ℝ) → FiniteMeasure Boundary)
      (hm : Measurable (fun x => (C x : Measure Boundary))),
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      (∀ᵐ x ∂Pstd, 0 < Insert.perimeter a C x ∧ Insert.perimeter a C x < ⊤) ∧
      Integrable (Insert.moment a C) Pstd ∧
      ∀ q : ℝ, 0 < q → ∀ ζ : ℂ, IsPrimitiveRoot ζ 3 →
        IsProbabilityMeasure (law q a C hm) ∧
        law q a C hm = (Insert.biasLaw a C).map
          ((KernelLength.data (insertedKernel q a C hm)).state ∘ affine q a) ∧
        TranslationTail.Formula (law q a C hm) ζ q (speed q a) (4/a^2 - 2) := by
  have ha' : a < 2 := by nlinarith
  obtain ⟨s,C,hs,hm,hl,_,hf⟩ := subcritical_exists ha ha'
  have hp := positive_perimeter ha ha' hs.tendsto_atTop hm hl hf
  have hi := Star.moment_integrable ha hhi hs.tendsto_atTop hm hl
  refine ⟨C,hm,?_,hp,hi,?_⟩
  · intro r hr ht
    exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl (fun i => ⟨r i,hr i⟩) ht
  · intro q hq ζ hζ
    obtain ⟨hprob,hF⟩ := radial_translation hq hζ hs.tendsto_atTop hm hl hp hi
    exact ⟨hprob,law_eq_bias hm hq hp,hF⟩

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

