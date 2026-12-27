import DiskDet.ThreePointObservation

/-! # Weighting the full radial field and measure before centering -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace ThreePoint

open Subcritical DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] Chart.prob_std

variable {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2)


theorem map_normalized {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (DiskDet.Boundary.normalize μ (g ∘ f))).map f =
      (μ.map f).withDensity (DiskDet.Boundary.normalize (μ.map f) g) := by
  rw [SequenceLaw.map_density_comp μ hf (show Measurable (DiskDet.Boundary.normalize (μ.map f) g) from
    hg.div_const _)]
  have he : DiskDet.Boundary.normalize (μ.map f) g ∘ f = DiskDet.Boundary.normalize μ (g ∘ f) := by
    funext x
    rw [Function.comp_apply,DiskDet.Boundary.normalize,DiskDet.Boundary.normalize,lintegral_map hg hf]
    rfl
  rw [he]

variable (B : SmoothBasis) (L : ℝ≥0) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

def weightedPair (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ) (L : ℝ≥0)
    (a b : Charges) (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2) (i : ℕ × ℕ) :=
  let μ := (qDisk B (ensemble ha) a.q a.β L).toMeasure
  let D := density B det ζ a b (radialRecord ha).toMeasure (radialRecord hb).toMeasure
    (power a.β) (power b.β) i
  μ.withDensity (DiskDet.Boundary.normalize μ (D ∘ centerField B))

theorem weighted_center {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) (i : ℕ × ℕ) :
    (weightedPair B det ζ L a b ha hb i).map (centerField B) = radialTilt B det ζ a b ha hb i := by
  have d := radial_admissible ha hra hζ
  have e := radial_admissible hb hrb hζ
  have hm : Measurable (density B det ζ a b (radialRecord ha).toMeasure
      (radialRecord hb).toMeasure (power a.β) (power b.β) i) := by
    rw [density_eq B hdet d e]
    exact (measurable_weight ζ a b (harmonicHead d i.2).measurable_correction
      (harmonicHead e i.2).measurable_correction).ennreal_ofReal.comp (measurable_extract _ _ _)
  unfold weightedPair
  dsimp only
  rw [map_normalized _ (measurable_centerField B) hm,centered_eq_target B L ha]
  rfl

theorem pair_weighting {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) :
    let P := weightedPair B det ζ L a b ha hb
    let Q := qDisk B (ensemble hb) b.q b.β L
    (∀ i, IsProbabilityMeasure (P i) ∧
      (P i).map (cutoffPair B i ∘ centerField B) =
        Q.toMeasure.map (cutoffPair B i ∘ centerField B)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = (P i).map (centerField B)) ∧
      Tendsto laws atTop (𝓝 (Q.map (measurable_centerField B).aemeasurable)) := by
  obtain ⟨hi,laws,he,hl⟩ := radial_weighting B ha hb hdet hζ hra hrb
  have hw := weighted_center B L ha hb hdet hζ hra hrb
  dsimp only
  refine ⟨fun i => ?_,laws,fun i => (he i).trans (hw i).symm,?_⟩
  · have hmap : Measurable (cutoffPair B i) := by
      have hm : Measurable (sumPair (n := i.1) (k := 2*i.2) B) := by unfold sumPair; fun_prop
      exact hm.comp (measurable_extract _ _ _)
    constructor
    · constructor
      have h1 := @IsProbabilityMeasure.measure_univ _ _ _ (hi i).1
      rw [← hw i,Measure.map_apply (measurable_centerField _) MeasurableSet.univ,preimage_univ] at h1
      exact h1
    · rw [← Measure.map_map hmap (measurable_centerField _),← Measure.map_map hmap
        (measurable_centerField _),hw i,centered_eq_target B L hb]
      exact (hi i).2
  · have hu : (qDisk B (ensemble hb) b.q b.β L).map (measurable_centerField B).aemeasurable =
        radialTarget B b hb := by
      apply ProbabilityMeasure.toMeasure_injective
      exact centered_eq_target B L hb
    rw [hu]
    exact hl

end ThreePoint

end DiskDet.Sobolev.Change

