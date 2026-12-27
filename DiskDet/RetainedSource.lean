import DiskDet.RetainedDisk
import DiskDet.ClusterWeighting

/-! # Weighting a joint record without assuming source recovery -/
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

/-- The source comes with a recorded length. It need not be a measurable
function of its field. Weight the observed field and length jointly. -/
def jointWeight (B : SmoothBasis) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ)
    (a b : Charges) (P : Measure State) (r : ℝ) (hb : b.β ∈ Ioo (0:ℝ) 2)
    (i : ℕ × ℕ) : Measure Output :=
  let μ := (sampleLaw a.q P).map (retain B)
  let D := density B det ζ a b P (radialRecord hb).toMeasure r (power b.β) i
  μ.withDensity (DiskDet.Boundary.normalize μ (D ∘ Prod.fst))

include d hdet hrb in
theorem jointWeight_eq (i : ℕ × ℕ) :
    jointWeight B det ζ a b P r hb i =
      (ModeChange.tilted (diskData B d) (diskData B (radial_admissible hb hrb d.hζ)) ζ i).map
        (retain B) := by
  let e := radial_admissible hb hrb d.hζ
  let μ := sampleLaw a.q P
  let D := density B det ζ a b P (radialRecord hb).toMeasure r (power b.β) i
  let R := ratioAt (diskData B d) (diskData B e) ζ i
  have hm : Measurable R :=
    (measurable_weight ζ a b (harmonicHead d i.2).measurable_correction
      (harmonicHead e i.2).measurable_correction).ennreal_ofReal
  have hD : Measurable D := by
    unfold D
    rw [density_eq B hdet d e]
    exact hm.comp (measurable_extract _ _ _)
  have he : D ∘ centeredSample B =ᵐ[μ] R ∘ head i.1 i.2 := by
    unfold D
    rw [density_eq B hdet d e]
    filter_upwards [extract_sample B d i.1 i.2] with z hz
    exact congrArg R hz
  unfold jointWeight
  dsimp only
  rw [← map_normalized μ (retain_meas B) (hD.comp measurable_fst)]
  apply congrArg (Measure.map (retain B))
  apply withDensity_congr_ae
  have hi : (∫⁻ z, D (centeredSample B z) ∂μ) = ∫⁻ z, R (head i.1 i.2 z) ∂μ :=
    lintegral_congr_ae he
  filter_upwards [he] with z hz
  change D (centeredSample B z) / (∫⁻ z, D (centeredSample B z) ∂μ) =
    R (head i.1 i.2 z) / ∫⁻ z, R (head i.1 i.2 z) ∂μ
  rw [hi]
  exact congrArg (fun x : ℝ≥0∞ => x / ∫⁻ z, R (head i.1 i.2 z) ∂μ) hz

include d hdet hrb in
theorem jointWeight_field (i : ℕ × ℕ) :
    (jointWeight B det ζ a b P r hb i).map Prod.fst =
      reweighted B det ζ a b P (radialRecord hb).toMeasure r (power b.β) i := by
  rw [jointWeight_eq B hb hdet d hrb,Measure.map_map measurable_fst (retain_meas B),
    reweighted_eq B hdet d (radial_admissible hb hrb d.hζ)]
  rfl

include d hdet hrb in
theorem jointWeight_limit :
    ∃ p : ℕ × ℕ → ProbabilityMeasure Output,
      (∀ i, (p i).toMeasure = jointWeight B det ζ a b P r hb i) ∧
      Tendsto (fieldLaw ∘ p) atTop (𝓝 (radialTarget B b hb)) := by
  obtain ⟨_,f,hf,ht⟩ := change_disk B hdet d (radial_admissible hb hrb d.hζ)
  have hprob (i) : IsProbabilityMeasure (jointWeight B det ζ a b P r hb i) := by
    rw [jointWeight_eq B hb hdet d hrb]
    letI := (match_blocks B d (radial_admissible hb hrb d.hζ) i).1
    exact Measure.isProbabilityMeasure_map (retain_meas B).aemeasurable
  let p i := ProjectionLimit.asProbability _ (hprob i)
  have he : fieldLaw ∘ p = f := by
    funext i
    apply ProbabilityMeasure.toMeasure_injective
    exact (jointWeight_field B hb hdet d hrb i).trans (hf i).symm
  exact ⟨p,fun _ => rfl,he.symm ▸ ht⟩

end Retained

end DiskDet.Sobolev.Change

