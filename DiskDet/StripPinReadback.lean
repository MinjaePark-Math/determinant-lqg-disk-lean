import DiskDet.StripPinObservation

/-! Recovering shifted semicircle observations from the corrected Gaussian field. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle HarmonicMass Sobolev
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (A : SmoothBasis) {r : ℝ}

open TripleAction.Palm.MarkLimit
variable (q : ℝ)

def weightedSource :=
  freeSource.withDensity (HalfPlane.tilt q (fullVariance 0 one_pos) ∘
    fun ω => -fullMean A 0 1 ω)

theorem weighted_ae : ae (weightedSource A q) = ae freeSource := by
  have hm : Measurable (HalfPlane.tilt q (fullVariance 0 one_pos) ∘
      fun ω => -fullMean A 0 1 ω) := by
    have h := (full_meas A 0 1).neg
    exact (measurable_const.mul h |>.sub measurable_const).exp.ennreal_ofReal
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' hm.aemeasurable
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).ae_le

def decode (h : H0) : FreeSample := (coordinates A h).1

theorem decode_meas : Measurable (decode A) :=
  measurable_fst.comp (measurable_coordinates A)

theorem decode_sample : ∀ᵐ ω ∂freeSource, decode A (diskSample A ω) = ω := by
  filter_upwards [Block.whole_coordinates A] with ω h
  have h0 := h 0
  rw [zero_smul,add_zero] at h0
  exact congrArg Prod.fst h0

def translated (ω : FreeSample) := diskSample A ω + q • unitCorrection

theorem translated_meas : Measurable (translated A q) :=
  (sum_centeredLaw A).measurable.add measurable_const

def adjust := decode A ∘ translated A q

theorem adjust_meas : Measurable (adjust A q) :=
  (decode_meas A).comp (translated_meas A q)

theorem translate_law :
    (weightedSource A q).map (translated A q) = freeSource.map (diskSample A) := by
  have h := pin_pair A 0 one_pos
  rw [rebase_eq A 0 one_pos] at h
  exact HalfPlane.cancel_shift h (sum_centeredLaw A).measurable (full_meas A 0 1).neg q

theorem adjust_law : MeasurePreserving (adjust A q) (weightedSource A q) freeSource := by
  refine ⟨adjust_meas A q,?_⟩
  rw [adjust,← Measure.map_map (decode_meas A) (translated_meas A q),translate_law,
    Measure.map_map (decode_meas A) (show Measurable (diskSample A) from (sum_centeredLaw A).measurable)]
  exact (Measure.map_congr (show (decode A ∘ diskSample A) =ᵐ[freeSource] id
    from decode_sample A)).trans Measure.map_id

theorem adjust_ae : ∀ᵐ ω ∂freeSource, diskSample A (adjust A q ω) = translated A q ω := by
  rw [← weighted_ae A q]
  have h : ∀ᵐ z ∂freeSource.map (diskSample A), diskSample A (decode A z) = z :=
    ae_map_iff (sum_centeredLaw A).measurable.aemeasurable
      (measurableSet_eq_fun ((sum_centeredLaw A).measurable.comp (decode_meas A)) measurable_id)
      |>.mpr ((decode_sample A).mono fun _ e => congrArg (diskSample A) e)
  rw [← translate_law A q] at h
  exact ae_of_ae_map (translated_meas A q).aemeasurable h

theorem adjust_mean (x : ℝ) (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource, fullMean A x r (adjust A q ω) = fullMean A x r ω + q * pinCov A x r := by
  have he := HalfPlane.cancel_shift (pin_observation A x hr) (observe_meas A x r)
    (full_meas A 0 1).neg q
  have h : ∀ᵐ z ∂freeSource.map (observeArc A x r), fullMean A x r (decode A z.1) = z.2 := by
    apply (ae_map_iff (observe_meas A x r).aemeasurable
      (measurableSet_eq_fun ((full_meas A x r).comp ((decode_meas A).comp measurable_fst))
        measurable_snd)).mpr
    exact (decode_sample A).mono fun _ e => congrArg (fullMean A x r) e
  rw [← he] at h
  rw [← weighted_ae A q]
  exact ae_of_ae_map ((observe_meas A x r).add measurable_const).aemeasurable h

end DiskDet.DiameterGreen
