import DiskDet.StripMovingMarkedEmbedding

/-! Theorem 1.7 for any normalization of Haar measure and the identified harmonic family. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Paper
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge Sobolev.Change
open Palm.MarkLimit.Block
open Strip.Radius.Fixed.Reconstruct.Moving (harmonicFamily paperConstant paperLength
  paperConstant_pos paperLength_meas harmonic_part marked_embedding uniform_embedding)
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
variable (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
def quotient (D : SmoothBasis) (p : ℝ) :=
  (perimeterLaw (paperConstant A ha) (2 + 4 / a^2)).bind
    (surfaceLaw target D p a (harmonicFamily A ha))

theorem haar {M : Measure Triple} (hm : DiskHaar target M)
    (B₀ D : SmoothBasis) {p : ℝ} (hp : 0 < p) :
    let L := localLaw B₀ p (boundaryCharge a)
    let μ := quotient A ha D p
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
      SigmaFinite (c⁻¹ • μ) ∧ Uniform L M (change target) (c⁻¹ • μ) (chartOf target) ∧
      ∀ δ, Uniform L M (change target) δ (chartOf target) → δ = c⁻¹ • μ :=
  any_haar_mixture target hm B₀ D hp ha.1 (uniform_embedding A ha).2.1

theorem criterion {M : Measure Triple} (hm : DiskHaar target M)
    (B₀ D : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    let L := localLaw B₀ p b
    (2 ≤ b ↔ Embedded L M (change target) (chartOf target)) ∧
    (Embedded L M (change target) (chartOf target) ↔ Marked L (change target) (inverseEdge target)) ∧
    (2 ≤ b → ∃ (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 2), boundaryCharge a = b ∧
      0 < paperConstant A ha ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ M = c • imageHaar target ∧
        SigmaFinite (c⁻¹ • quotient A ha D p) ∧
        Uniform L M (change target) (c⁻¹ • quotient A ha D p) (chartOf target) ∧
        ∀ δ, Uniform L M (change target) δ (chartOf target) →
          δ = c⁻¹ • quotient A ha D p) := by
  obtain ⟨h₁,h₂⟩ := Palm.MarkLimit.embedding_criterion hm B₀ hp hb
  refine ⟨h₁,h₂,?_⟩
  intro h
  obtain ⟨a,⟨ha,he⟩,_⟩ := (beta_iff b).mpr h
  refine ⟨a,ha,he,paperConstant_pos A ha,?_⟩
  subst b
  exact haar A ha hm B₀ D hp

end DiskDet.TripleAction.Paper
