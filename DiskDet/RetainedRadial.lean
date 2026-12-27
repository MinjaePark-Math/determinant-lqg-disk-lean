import DiskDet.RetainedGraph

/-! # Singularity with the target for subcritical radial records -/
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


open ThreePoint Forecast Subcritical RecoveredModes

variable (B : SmoothBasis) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

theorem target_eq :
    (radialTarget B b hb).toMeasure.map (keep B hb) =
      (sampleLaw b.q (radialRecord hb).toMeasure).map (retain B) := by
  change ((sampleLaw b.q (radialRecord hb).toMeasure).map (centeredSample B)).map _ = _
  rw [Measure.map_map (keep_meas B hb) (measurable_centeredSample B)]
  exact Measure.map_congr (retain_eq B hb b.hq)

theorem target_full :
    ∀ᵐ w ∂(radialTarget B b hb).toMeasure, (keep B hb w).2.toMeasure.IsOpenPosMeasure := by
  change ∀ᵐ w ∂(sampleLaw b.q (radialRecord hb).toMeasure).map (centeredSample B), _
  have hm := full_meas (ν := fun w => (keep B hb w).2.toMeasure)
    (measurable_subtype_coe.comp (keep_meas B hb).snd)
  apply (ae_map_iff (measurable_centeredSample B).aemeasurable hm).mpr
  filter_upwards [retain_eq B hb b.hq,sample_full hb b.q] with z he hf
  rw [Function.comp_apply] at he
  rw [he]
  exact hf

variable {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
    (hrb : b.r = boundaryCharge b.β)

include hdet hζ hra hrb in
theorem radial_joint (i : ℕ × ℕ) :
    (radialTilt B det ζ a b ha hb i).map (keep B ha) =
      (ModeChange.tilted (diskData B (radial_admissible ha hra hζ))
        (diskData B (radial_admissible hb hrb hζ)) ζ i).map (retain B) := by
  let d := radial_admissible ha hra hζ
  let e := radial_admissible hb hrb hζ
  rw [radialTilt,reweighted_eq B hdet d e,Measure.map_map (keep_meas B ha)
    (measurable_centeredSample B)]
  have hu : ModeChange.tilted (diskData B d) (diskData B e) ζ i ≪
      sampleLaw a.q (radialRecord ha).toMeasure := withDensity_absolutelyContinuous _ _
  exact Measure.map_congr (hu.ae_le (retain_eq B ha a.hq))

include hdet hζ hra hrb in
theorem radial_singular (hab : a.β ≠ b.β)
    {i : ℕ → ℕ × ℕ} (hi : Tendsto i atTop atTop)
    {p : ℕ → ProbabilityMeasure Output} {μ : ProbabilityMeasure Output}
    (hp : ∀ k, (p k).toMeasure = (radialTilt B det ζ a b ha hb (i k)).map (keep B ha))
    (hl : Tendsto p atTop (𝓝 μ)) (hf : fieldLaw μ = radialTarget B b hb) :
    μ.toMeasure.MutuallySingular ((radialTarget B b hb).toMeasure.map (keep B hb)) := by
  have hs : rate a ≠ rate b := by
    rw [rate,rate,hra,hrb,speed_eq ha.1,speed_eq hb.1]
    exact UnmodifiedBoundary.different_speeds ha.1 hb.1 hab
  have hμ := joint_dom (radial_admissible ha hra hζ) (radial_admissible hb hrb hζ) B hi
    (fun k => (hp k).trans (radial_joint B ha hb hdet hζ hra hrb _)) hl
  have hν (τ : ℝ) : ((radialTarget B b hb).toMeasure.map (keep B hb)).map (turn (rate b) τ) ≪
      (radialTarget B b hb).toMeasure.map (keep B hb) := by
    rw [target_eq]
    exact target_ac (radial_admissible hb hrb hζ) B τ
  exact graph_singular (fun w => (keep B hb w).2) (keep_meas B hb).snd hs
    (congrArg ProbabilityMeasure.toMeasure hf) (target_full B hb) hμ hν

end Retained

end DiskDet.Sobolev.Change

