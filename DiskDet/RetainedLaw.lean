import DiskDet.RetainedTight

/-! # The original unit perimeter carried by the observed field -/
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
open Forecast ThreePoint Subcritical SequenceLaw RecoveredModes

variable (B : SmoothBasis) {a b : Charges} {ζ : ℂ} {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 2)
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

def keep (w : H0) : Output := (w,boundaryRead hβ (Raw.read B w))

theorem keep_meas : Measurable (keep B hβ) :=
  measurable_id.prodMk ((boundaryRead_meas hβ).comp (Raw.measurable_read B))

def observePair (z : DiskPair) : DiskPair := (centerField B z,z.2)

theorem observePair_meas : Measurable (observePair B) :=
  (measurable_centerField B).prodMk measurable_snd

theorem original (L : ℝ≥0) {p : ℝ} (hp : 0 < p) (S : Set DiskPair) (hS : MeasurableSet S) :
    ∀ᵐ z ∂(qDisk B (ensemble hβ) p β L).toMeasure,
      observePair B z ∈ S ↔ (giveLength L ∘ keep B hβ ∘ centerField B) z ∈ S := by
  rw [← produce_law hβ B L hp]
  have hm : MeasurableSet {z | observePair B z ∈ S ↔ (giveLength L ∘ keep B hβ ∘ centerField B) z ∈ S} := by
    have hx := observePair_meas B hS
    have hy := ((giveLength_cont L).measurable.comp ((keep_meas B hβ).comp (measurable_centerField B))) hS
    convert (hx.inter hy).union (hx.compl.inter hy.compl) using 1
    ext z
    simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_preimage]
    tauto
  apply (ae_map_iff (produce_meas hβ B L).aemeasurable hm).mpr
  filter_upwards [centered_modes hβ B L hp] with z hz
  simp only [Function.comp_apply,keep,hz]
  rfl

theorem original_weighted (L : ℝ≥0) {det : (ℂ → ℝ) → ℝ} (hdet : PolyakovAlvarez det)
    (hζ : IsPrimitiveRoot ζ 3) (hra : a.r = boundaryCharge a.β)
    (hrb : b.r = boundaryCharge b.β) (i : ℕ × ℕ) :
    (weightedPair B det ζ L a b ha hb i).map (observePair B) =
      ((radialTilt B det ζ a b ha hb i).map (keep B ha)).map (giveLength L) := by
  have hu : weightedPair B det ζ L a b ha hb i ≪ (qDisk B (ensemble ha) a.q a.β L).toMeasure :=
    withDensity_absolutelyContinuous _ _
  rw [← weighted_center B L ha hb hdet hζ hra hrb,
    Measure.map_map (keep_meas B ha) (measurable_centerField B),
    Measure.map_map (giveLength_cont L).measurable ((keep_meas B ha).comp (measurable_centerField B))]
  ext S hS
  rw [Measure.map_apply (observePair_meas B) hS,Measure.map_apply
    ((giveLength_cont L).measurable.comp ((keep_meas B ha).comp (measurable_centerField B))) hS]
  apply measure_congr
  filter_upwards [hu.ae_le (original B ha L a.hq S hS)] with z hz
  exact propext hz

def retain (z : Sample) : Output := (centeredSample B z,z.2.2)

theorem retain_meas : Measurable (retain B) :=
  (measurable_centeredSample B).prodMk (measurable_snd.comp measurable_snd)

theorem retain_eq {p : ℝ} (hp : 0 < p) :
    keep B hβ ∘ centeredSample B =ᵐ[sampleLaw p (radialRecord hβ).toMeasure] retain B := by
  have h := realization_law hβ p
  rw [← h.map_eq]
  apply (ae_map_iff h.measurable.aemeasurable (show MeasurableSet
    {z | (keep B hβ ∘ centeredSample B) z = retain B z} from
      (((keep_meas B hβ).comp (measurable_centeredSample B)).prodMk (retain_meas B))
        isClosed_diagonal.measurableSet)).mpr
  filter_upwards [centered_modes hβ B 1 hp,center_sample hβ B 1 hp] with z hz hc
  simp only [Function.comp_apply] at hc
  rw [hc] at hz
  simp only [Function.comp_apply,keep,hz]
  rfl

end Retained

end DiskDet.Sobolev.Change
