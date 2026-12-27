import DiskDet.SubcriticalBias

/-! # A version of the limiting circle law and independence from the subsequence -/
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

variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

def circle (ha : a ∈ Ioo (0:ℝ) 2) : (ℕ → ℝ) → FiniteMeasure Boundary :=
  Classical.choose (subcritical_circle ha.1 ha.2)

theorem circle_meas : Measurable (fun x => (circle ha x : Measure Boundary)) :=
  (Classical.choose_spec (subcritical_circle ha.1 ha.2)).1

theorem circle_limit : CriticalLength.InProbability Pstd (approx a) (circle ha) :=
  (Classical.choose_spec (subcritical_circle ha.1 ha.2)).2.1

theorem circle_support : ∀ᵐ x ∂Pstd, (circle ha x : Measure Boundary).support = univ :=
  (Classical.choose_spec (subcritical_circle ha.1 ha.2)).2.2.2

theorem circle_subseq :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (circle ha x)) :=
  circle_limit ha id strictMono_id

theorem circle_unique {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (h : CriticalLength.InProbability Pstd (approx a) C) : circle ha =ᵐ[Pstd] C := by
  obtain ⟨s,hs,hx⟩ := circle_subseq ha
  obtain ⟨t,ht,hy⟩ := h s hs
  filter_upwards [hx,hy] with x h₁ h₂
  exact tendsto_nhds_unique (h₁.comp ht.tendsto_atTop) h₂

theorem circle_radial (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1) (ht : Tendsto r atTop (𝓝 1)) :
    CriticalLength.InProbability Pstd
      (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) (circle ha) := by
  obtain ⟨s,hs,hx⟩ := circle_subseq ha
  exact Arbitrary.arbitrary_sequence ha.1 ha.2 hs.tendsto_atTop hx (fun i => ⟨r i,hr i⟩) ht

theorem circle_perimeter :
    ∀ᵐ x ∂Pstd, 0 < Insert.perimeter a (circle ha) x ∧ Insert.perimeter a (circle ha) x < ⊤ := by
  obtain ⟨s,hs,hx⟩ := circle_subseq ha
  exact positive_perimeter ha.1 ha.2 hs.tendsto_atTop (circle_meas ha) hx (circle_support ha)

theorem circle_moment : Integrable (Insert.moment a (circle ha)) Pstd := by
  obtain ⟨s,hs,hx⟩ := circle_subseq ha
  exact all_bias_moments ha.1 ha.2 hs.tendsto_atTop (circle_meas ha) hx (circle_support ha)

theorem circle_formula {q : ℝ} (hq : 0 < q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    IsProbabilityMeasure (law q a (circle ha) (circle_meas ha)) ∧
    TranslationTail.Formula (law q a (circle ha) (circle_meas ha)) ζ q (speed q a) (4/a^2 - 2) := by
  obtain ⟨s,hs,hx⟩ := circle_subseq ha
  exact radial_translation hq hζ hs.tendsto_atTop (circle_meas ha) hx
    (circle_perimeter ha) (circle_moment ha)

end Shift

end Barrier

end Chart
end DiskDet.Sobolev

