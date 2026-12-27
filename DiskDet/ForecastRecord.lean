import DiskDet.RetainedSource

/-! # Conditional reconstruction from a possibly critical source record -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation

open ThreePoint Forecast Subcritical
variable (B : SmoothBasis) {P : Measure State} [IsProbabilityMeasure P]
    {a b : Charges} {ζ : ℂ} {r : ℝ} (hb : b.β ∈ Ioo (0:ℝ) 2)
    {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (d : Admissible P a ζ r) (hrb : b.r = boundaryCharge b.β)
variable (L : ℝ≥0)

include d hrb in
theorem revised_limit :
    let e := radial_admissible hb hrb d.hζ
    let U := ModeChange.tilted (diskData B d) (diskData B e) ζ
    let Q := sampleLaw b.q (radialRecord hb).toMeasure
    ∃ laws : ℕ × ℕ → ProbabilityMeasure Output,
      (∀ i, (laws i).toMeasure = (U i).map (revise B L hb i)) ∧
      Tendsto laws atTop (𝓝 (ProjectionLimit.asProbability (Q.map (ideal hb L B))
        (Measure.isProbabilityMeasure_map (ideal_meas hb L B).aemeasurable))) := by
  intro e U Q
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI hUE (i) : IsProbabilityMeasure (U i) := (match_blocks B d e i).1
  let V (i : ℕ × ℕ) := fromBlock hb L B i ∘ head i.1 i.2
  have hv (i) : Measurable (V i) := (fromBlock_meas _ _ _ i).comp (measurable_head _ _)
  refine ⟨fun i => ProjectionLimit.asProbability ((U i).map (revise B L hb i))
    (Measure.isProbabilityMeasure_map (revise_meas B L hb i).aemeasurable),fun _ => rfl,?_⟩
  apply ProjectionLimit.varying U Q (revise_meas B L hb) (ideal_meas hb L B) hv hv
  · intro i
    unfold V
    rw [← Measure.map_map (fromBlock_meas hb L B i) (measurable_head _ _),
      ← Measure.map_map (fromBlock_meas hb L B i) (measurable_head _ _)]
    exact congrArg (Measure.map (fromBlock hb L B i)) (match_blocks B d e i).2
  · intro r hr
    have he (i) (z : Sample) : dist (V i z) (revise B L hb i z) =
        dist (evalBlock B (head i.1 i.2 z)) (centeredSample B z) := by
      simp only [V,Function.comp_apply,fromBlock,revise,Function.uncurry,amend,Prod.dist_eq,
        dist_self,dist_add_right,max_eq_left dist_nonneg]
    simp_rw [he]
    exact source_error B d e r hr
  · exact WeakCompactness.tail Q hv (ideal_meas hb L B) (target_limit L B hb hrb)

include hdet d hrb in
theorem adjust_record (i : ℕ × ℕ) :
    (jointWeight B det ζ a b P r hb i).map (adjust B L hb i ∘ Prod.fst) =
      (ModeChange.tilted (diskData B d) (diskData B (radial_admissible hb hrb d.hζ)) ζ i).map
        (revise B L hb i) := by
  let e := radial_admissible hb hrb d.hζ
  rw [← Measure.map_map (adjust_meas B L hb i) measurable_fst,
    jointWeight_field B hb hdet d hrb,reweighted_eq B hdet d e,
    Measure.map_map (adjust_meas B L hb i) (measurable_centeredSample B)]
  have hu : ModeChange.tilted (diskData B d) (diskData B e) ζ i ≪
      sampleLaw a.q P := withDensity_absolutelyContinuous _ _
  apply Measure.map_congr
  filter_upwards [hu.ae_le (extract_sample B d i.1 i.2)] with z hz
  simp only [Function.comp_apply] at hz
  simp only [Function.comp_apply,adjust,revise,hz]

def Reconstructed (B : SmoothBasis) (L : ℝ≥0) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ)
    (a b : Charges) (P : Measure State) (r : ℝ) (hb : b.β ∈ Ioo (0:ℝ) 2) : Prop :=
  ∃ laws : ℕ × ℕ → Ensemble,
    (∀ i, (laws i).toMeasure = (jointWeight B det ζ a b P r hb i).map
      (giveLength L ∘ adjust B L hb i ∘ Prod.fst)) ∧
    Tendsto laws atTop (𝓝 (qDisk B (ensemble hb) b.q b.β L))

include hdet d hrb in
theorem cross_record : Reconstructed B L det ζ a b P r hb := by
  obtain ⟨laws,hE,ht⟩ := revised_limit B hb d hrb L
  refine ⟨fun i => resize L (laws i),fun i => ?_,?_⟩
  · change (resize L (laws i)).toMeasure = _
    rw [resize,ProbabilityMeasure.toMeasure_map,hE,← adjust_record B hb hdet d hrb L i,
      Measure.map_map (giveLength_cont L).measurable ((adjust_meas B L hb i).comp measurable_fst)]
  · let μ := ProjectionLimit.asProbability ((sampleLaw b.q (radialRecord hb).toMeasure).map
      (ideal hb L B)) (Measure.isProbabilityMeasure_map (ideal_meas hb L B).aemeasurable)
    have he : resize L μ = qDisk B (ensemble hb) b.q b.β L :=
      ProbabilityMeasure.toMeasure_injective (ideal_law B L hb hrb)
    rw [← he]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws μ ht (giveLength_cont L)

end Retained

end DiskDet.Sobolev.Change

