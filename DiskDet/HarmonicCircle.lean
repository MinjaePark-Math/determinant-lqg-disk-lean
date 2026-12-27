import DiskDet.NormalizedCircle
import DiskDet.SubcriticalRecovery

/-! # Reading the radial chaos from the centered harmonic distribution -/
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

open ModeChange.Subcritical PerimeterDimension

theorem harmonic_read (B : SmoothBasis) :
    ∀ᵐ x ∂Pstd, Raw.read B (Raw.harmonicPart x) = x := by
  filter_upwards [gaussian_field_ae] with x hx
  exact Raw.read_harmonic B hx.2.2.1.summable

theorem harmonic_chaos (B : SmoothBasis) {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ F : H0 → FiniteMeasure Boundary,
      Measurable (fun h => (F h : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) (F ∘ Raw.harmonicPart)) ∧
      ∀ᵐ x ∂Pstd, (F (Raw.harmonicPart x) : Measure Boundary).support = univ ∧
        NoAtoms (F (Raw.harmonicPart x) : Measure Boundary) ∧
        IsProbabilityMeasure (unit (F (Raw.harmonicPart x))) ∧
        fullMassDimension (unit (F (Raw.harmonicPart x))) = ENNReal.ofReal (1-a^2/4) := by
  obtain ⟨C,hm,hl,_,hc⟩ := subcritical_dimension ha ha'
  refine ⟨C ∘ Raw.read B,hm.comp (Raw.measurable_read B),?_,?_⟩
  · intro r hr ht u hu
    obtain ⟨v,hv,h⟩ := hl r hr ht u hu
    refine ⟨v,hv,?_⟩
    filter_upwards [h,harmonic_read B] with x hx he
    simpa only [Function.comp_apply,he] using hx
  · filter_upwards [hc,harmonic_read B] with x hx he
    simp only [Function.comp_apply,he]
    exact hx

theorem chaos_from_observation (B : SmoothBasis) {p q a : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (ha' : a < 2) :
    ∃ F : H0 → FiniteMeasure Boundary,
      Measurable (fun h => (F h : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability (positive B p q)
          (fun i h => radialMeasure arcLaw a (hr i).1 (hr i).2 (noise B q h)) F) ∧
      ∀ᵐ h ∂positive B p q, (F h : Measure Boundary).support = univ ∧
        NoAtoms (F h : Measure Boundary) ∧ IsProbabilityMeasure (unit (F h)) ∧
        fullMassDimension (unit (F h)) = ENNReal.ofReal (1-a^2/4) := by
  obtain ⟨C,hm,hl,_,hc⟩ := subcritical_dimension ha ha'
  have ht := (noise_law B hp hq).quasiMeasurePreserving
  have hprop := ht.ae hc
  have hmeas := hm.comp ht.measurable
  refine ⟨C ∘ noise B q,hmeas,?_,hprop⟩
  intro r hr h u hu
  obtain ⟨v,hv,hv'⟩ := hl r hr h u hu
  have hh := ht.ae hv'
  exact ⟨v,hv,hh⟩


end Barrier

end Chart
end DiskDet.Sobolev

