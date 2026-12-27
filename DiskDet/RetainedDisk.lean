import DiskDet.RetainedRadial
import DiskDet.RetainedLength

/-! # Proposition 4.11 for the subcritical radial construction -/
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

variable (B : SmoothBasis) (L : ℝ≥0) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)
    {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
    (hrb : b.r = boundaryCharge b.β)

/-- A single family of normalized laws for all cutoffs. Along *any* diverging
pair of cutoffs it is tight, admits a converging subsequence, and every
limit has the target field law but is singular to the target joint law. -/
def Unmodified (B : SmoothBasis) (L : ℝ≥0) (det : (ℂ → ℝ) → ℝ) (ζ : ℂ)
    (a b : Charges) (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2) : Prop :=
  ∃ laws : ℕ × ℕ → Ensemble,
    (∀ i, (laws i).toMeasure = (weightedPair B det ζ L a b ha hb i).map (observePair B)) ∧
    ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
      IsTightMeasureSet (range fun k => (laws (i k)).toMeasure) ∧
      (∃ μ : Ensemble, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => laws (i (s k))) atTop (𝓝 μ)) ∧
      (∀ μ : Ensemble, Tendsto (laws ∘ i) atTop (𝓝 μ) →
        μ.toMeasure.map Prod.fst = (radialTarget B b hb).toMeasure ∧
        μ.toMeasure.MutuallySingular ((qDisk B (ensemble hb) b.q b.β L).toMeasure.map (observePair B)))

include hdet hζ hra hrb in
theorem unmodified (hL : 0 < L) (hab : a.β ≠ b.β) :
    Unmodified B L det ζ a b ha hb := by
  obtain ⟨f,hf,ht⟩ := (radial_weighting B ha hb hdet hζ hra hrb).2
  let p (i : ℕ × ℕ) := (f i).map (keep_meas B ha).aemeasurable
  have hp (i : ℕ × ℕ) : (p i).toMeasure = (radialTilt B det ζ a b ha hb i).map (keep B ha) := by
    rw [← hf]
    rfl
  have hfield : fieldLaw ∘ p = f := by
    funext i
    apply ProbabilityMeasure.toMeasure_injective
    change ((f i).toMeasure.map (keep B ha)).map Prod.fst = (f i).toMeasure
    rw [Measure.map_map measurable_fst (keep_meas B ha)]
    exact Measure.map_id
  refine ⟨fun i => resize L (p i),fun i => ?_,fun i hi => ?_⟩
  · rw [original_weighted B ha hb L hdet hζ hra hrb i,← hp]
    rfl
  have h : Tendsto (fieldLaw ∘ (p ∘ i)) atTop (𝓝 (radialTarget B b hb)) := by
    rw [← Function.comp_assoc,hfield]
    exact ht.comp hi
  refine ⟨resize_tight L (tight h),?_,?_⟩
  · obtain ⟨μ,s,hs,hm⟩ := exists_limit h
    exact ⟨resize L μ,s,hs,resize_limit L hm⟩
  · intro ν hν
    obtain ⟨μ,s,hs,hm,rfl⟩ := resize_lift L h hν
    have he := first_limit (p := fun k => p (i (s k))) (h.comp hs.tendsto_atTop) hm
    have hu := radial_singular B ha hb hdet hζ hra hrb hab (hi.comp hs.tendsto_atTop)
      (fun k => hp (i (s k))) hm he
    constructor
    · rw [resize_field,he]
    · rw [original_target B L hb]
      exact (length_embedding hL).mutuallySingular_map hu

include hζ hra hrb in
theorem unmodified_energy (hL : 0 < L) (hab : a.β ≠ b.β) :
    Unmodified B L energyDet ζ a b ha hb :=
  unmodified B L ha hb energyDet_formula hζ hra hrb hL hab

end Retained

end DiskDet.Sobolev.Change

