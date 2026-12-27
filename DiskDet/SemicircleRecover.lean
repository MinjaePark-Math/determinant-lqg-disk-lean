import DiskDet.SemicircleWeylRead
import DiskDet.HarmonicRecovery

/-! # Recover the three-point length with its semicircle normalization
The Borel map uses neither the bulk charge nor the perimeter. This gives
the recovery identity on the perimeter-biased sample, prior to the
identification with a disk sampled in another chart. -/
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart Sobolev.Change Barrier DiskInsertions
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000

open ModeChange.Subcritical HarmonicMass UniformEmbedding
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)

open ModeChange (boundaryCharge speed)

def recoverCentered (h : H0) : Measure BoundaryPoint :=
  (Insert.rawLength a (fromHarmonic B ha (boundaryCharge a • h - a • logField))).map Shift.rim

theorem recoverCentered_meas : Measurable (recoverCentered ha B) :=
  (Measure.measurable_map _ Shift.rim_meas).comp ((Insert.raw_meas a).comp
    ((fromHarmonic_meas B ha).comp ((measurable_const.smul measurable_id).sub measurable_const)))

def recoverLength (w : H0) : Measure BoundaryPoint :=
  let h := extractHarmonic B.e w
  HarmonicRecovery.scale (speed (boundaryCharge a) a) (coordinates B h).2 •
    recoverCentered ha B (removeMean B h)

theorem recoverLength_meas : Measurable (recoverLength ha B) := by
  have hh := measurable_extractHarmonic B.e
  have hm := (recoverCentered_meas ha B).comp ((removeMean_meas B).comp hh)
  have hc := (measurable_coordinates B).snd.comp hh
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [recoverLength,HarmonicRecovery.scale,Measure.smul_apply,smul_eq_mul]
  exact (measurable_const.mul hc).exp.ennreal_ofReal.mul ((Measure.measurable_coe ht).comp hm)

theorem centered_raw :
    ∀ᵐ ω ∂tiltedSource ha, ∀ p L,
      recoverCentered ha B (removeMean B (weylHarmonic ha B p L ω)) =
        (marked ha ω).map Shift.rim := by
  have hp : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  filter_upwards [weyl_coordinates ha B,hp.quasiMeasurePreserving.ae (ThreePoint.sample_harmonic ha),
    (tilt_ac ha).ae_le (length_from_harmonic B ha)] with ω h k he p L
  rw [(h p L).2,recoverCentered,k,add_sub_cancel_right,marked,he]
  rfl

theorem scale_mass {L : ℝ≥0} (hL : 0 < L) {ω : Ω}
    (h : 0 < perimeter ha ω ∧ perimeter ha ω < ⊤) :
    HarmonicRecovery.scale (speed (boundaryCharge a) a) (weylConstant ha L ω) =
      (L : ℝ≥0∞) / perimeter ha ω := by
  have hq := (radial_charge_pos ha).ne'
  have hn := ha.1.ne'
  have hm := ENNReal.toReal_pos h.1.ne' h.2.ne
  have he : speed (boundaryCharge a) a * weylConstant ha L ω =
      log L - log (perimeter ha ω).toReal := by
    unfold speed weylConstant
    field_simp
  rw [HarmonicRecovery.scale,he,Real.exp_sub,Real.exp_log (by exact_mod_cast hL : 0 < (L:ℝ)),
    Real.exp_log hm,ENNReal.ofReal_div_of_pos hm,ENNReal.ofReal_toReal h.2.ne,
    ENNReal.ofReal_coe_nnreal]

theorem recover_all :
    ∀ᵐ ω ∂tiltedSource ha, ∀ p (L : ℝ≥0), 0 < L →
      recoverLength ha B (produce ha B L p ω).1 =
        ThreePoint.underlying (produce ha B L p ω).2 := by
  filter_upwards [centered_raw ha B,weyl_coordinates ha B,markedPair_exact ha,
    (tilt_ac ha).ae_le (perimeter_bounds ha)] with ω h k he hm p L hL
  change HarmonicRecovery.scale _ (coordinates B (weylHarmonic ha B p L ω)).2 •
    recoverCentered ha B (removeMean B (weylHarmonic ha B p L ω)) =
    (L : ℝ≥0∞) • ThreePoint.underlying (markedPair ha ω).2
  rw [h p L,(k p L).1,scale_mass ha hL hm,he.2,unit,Measure.map_smul,smul_smul,div_eq_mul_inv]
  rfl

/-- The centered harmonic recovery formula with the actual Weyl constant.
All choices of the perimeter and the bulk parameter share one event. -/
theorem centered_recovery :
    ∀ᵐ ω ∂tiltedSource ha, ∀ p (L : ℝ≥0), 0 < L →
      recoverCentered ha B (removeMean B (weylHarmonic ha B p L ω)) =
      HarmonicRecovery.scale (-(speed (boundaryCharge a) a))
        (coordinates B (weylHarmonic ha B p L ω)).2 •
          ThreePoint.underlying (produce ha B L p ω).2 := by
  filter_upwards [recover_all ha B] with ω h p L hL
  rw [← h p L hL]
  simp only [recoverLength,weylHarmonic,HarmonicRecovery.scale,smul_smul,neg_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    ENNReal.ofReal_one,one_smul]


end DiskDet.Semicircle
end
