import DiskDet.RadialIdentification
import DiskDet.PalmTrioLink

/-! # The critical GFF boundary length on the semicircle probability space

At exponent two the paper fixes the length convention by its near-critical
limit. We use the same harmonic coefficients as in the semicircle averages
and retain the deterministic conversion factor at the endpoint.
-/
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier ModeChange.Subcritical PerimeterDimension
open TripleAction.Palm.MarkLimit.Block (criticalCircle circle_spec critical_normalized_dimension)
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance : Nonempty Boundary := ⟨pole⟩
local instance : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

def criticalLength (ω : FreeSample) : FiniteMeasure Boundary :=
  stretch 2 0 • criticalCircle ω.2

/-- Lemma A.1. The real scale is exactly 1 / (2 * (2 - β)). -/
theorem critical_passage {β : ℕ → ℝ} (hβ : ∀ i, β i ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto β atTop (𝓝 2)) :
    CriticalLength.InProbability freeSource
      (fun n ω => (1 / (2 * (2 - β n))).toNNReal • lengthLimit (hβ n) ω) criticalLength :=
  nearCritical_lengthLimit hβ ht
    (circle_spec.2.2 (fun n => (hβ n).1) (fun n => (hβ n).2) ht)

/-- Lemmas A.1 and A.2 at the endpoint. In particular a nonzero diffuse
measure of full support can have full-mass dimension zero. -/
theorem critical_geometry :
    ∀ᵐ ω ∂freeSource, criticalLength ω ≠ 0 ∧
      NoAtoms (criticalLength ω : Measure Boundary) ∧
      (criticalLength ω : Measure Boundary).support = univ ∧
      (criticalCircle ω.2 : Measure Boundary).support = univ ∧
      (criticalLength ω).normalize = (criticalCircle ω.2).normalize ∧
      fullMassDimension (criticalLength ω).normalize.toMeasure = 0 := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae circle_spec.2.1,
    hm.quasiMeasurePreserving.ae critical_normalized_dimension] with ω hx hd
  letI := hx.1
  letI := hx.2
  have hs := Measure.support_eq_univ (μ := (criticalCircle ω.2 : Measure Boundary))
  have hp := isOpen_univ.measure_pos (μ := (criticalCircle ω.2 : Measure Boundary)) univ_nonempty
  have hn : criticalCircle ω.2 ≠ 0 := fun h => hp.ne' (by rw [h];rfl)
  have he : (criticalLength ω).normalize = (criticalCircle ω.2).normalize :=
    normalized_scaled hn (stretch_pos 2 0)
  refine ⟨scaled_nonzero hn (stretch_pos 2 0),?_,?_,hs,he,he.symm ▸ hd⟩
  · change NoAtoms ((↑(stretch 2 0) : ℝ≥0∞) • (criticalCircle ω.2 : Measure Boundary))
    exact ⟨fun z => Measure.smul_absolutelyContinuous (measure_singleton z)⟩
  · have hu : unit (criticalLength ω) = unit (criticalCircle ω.2) :=
      unit_scale (stretch_pos 2 0) (criticalCircle ω.2)
    rw [← unit_support,hu,unit_support,hs]

/-- Lemma A.3 at the endpoint, with an explicit measurable readout. -/
theorem critical_harmonic (B : SmoothBasis) :
    ∃ F : H0 → FiniteMeasure Boundary, Measurable (fun h => (F h : Measure Boundary)) ∧
      ∀ᵐ ω ∂freeSource, criticalLength ω = F (freeHarmonic ω) := by
  refine ⟨fun h => stretch 2 0 • criticalCircle (Raw.read B h),?_,?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs
    change Measurable (fun h =>
      (stretch 2 0 • (criticalCircle (Raw.read B h) : Measure Boundary)) s)
    simp only [Measure.smul_apply]
    exact measurable_const.smul ((Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp (circle_spec.1.comp (Raw.measurable_read B))))
  · have hr : ∀ᵐ x ∂Pstd, Raw.read B (harmonicDistribution x) = x := by
      filter_upwards [harmonicDistribution_ae,harmonic_read B] with x hx he
      rw [hx]
      exact he
    have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
      measurePreserving_snd
    filter_upwards [hm.quasiMeasurePreserving.ae hr] with ω hω
    rw [freeHarmonic,hω]
    rfl

end DiskDet.Semicircle
