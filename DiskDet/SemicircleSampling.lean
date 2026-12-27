import DiskDet.SemicircleMarks

/-! # The joint law obtained from the semicircle mass tilt

The shift below is required by the change of reference length. We prove
the joint sampling formula and the independence of the bulk field. Relating
this law to an independently defined marked quantum disk is a separate step.
-/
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

variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (B : SmoothBasis)

def adjust (a : ℝ) (p : DiskPair) : DiskPair :=
  (p.1 - (2/a * log (lengthFactor a)) • oneImage, p.2)

theorem adjust_meas (a : ℝ) : Measurable (adjust a) :=
  (measurable_fst.sub measurable_const).prodMk measurable_snd

def markedPair (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  adjust a (ThreePoint.sample ha ω.2)

theorem markedPair_meas : Measurable (markedPair ha) :=
  (adjust_meas a).comp ((ThreePoint.sample_meas ha).comp measurable_snd)

theorem tilted_bulk :
    MeasurePreserving (freeBulk B) (tiltedSource ha) (gaussianLaw B.e).toMeasure := by
  rw [tiltedSource_product]
  have h : MeasurePreserving (Readout.field id (bulk B.e)) Pstd (gaussianLaw B.e).toMeasure := by
    refine ⟨Readout.measurable_field _ _, ?_⟩
    change (Pstd).map _ = (SequenceLaw.source 1).map _
    rw [TwoCharge.standard_source]
  exact h.comp measurePreserving_fst

theorem marked_independent : IndepFun (freeBulk B) (markedPair ha) (tiltedSource ha) := by
  rw [tiltedSource_product]
  exact indepFun_prod (Readout.measurable_field id (bulk B.e))
    ((adjust_meas a).comp (ThreePoint.sample_meas ha))

theorem markedPair_law :
    (tiltedSource ha).map (markedPair ha) = (ThreePoint.ensemble ha).toMeasure.map (adjust a) := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  change _ = ((ThreePoint.source ha).map (ThreePoint.sample ha)).map (adjust a)
  rw [← hm.map_eq,Measure.map_map (ThreePoint.sample_meas ha) hm.measurable,
    Measure.map_map (adjust_meas a) ((ThreePoint.sample_meas ha).comp hm.measurable)]
  rfl

theorem markedPair_exact :
    ∀ᵐ ω ∂tiltedSource ha,
      (markedPair ha ω).1 = freeHarmonic ω + a • logField -
        (2/a * log (perimeter ha ω).toReal) • oneImage ∧
      ThreePoint.underlying (markedPair ha ω).2 = (unit (marked ha ω)).map Shift.rim := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  have hp := (ThreePoint.source_ac ha).ae_le (Shift.circle_perimeter ha)
  filter_upwards [hm.quasiMeasurePreserving.ae (ThreePoint.exact_sample ha),
    hm.quasiMeasurePreserving.ae hp] with ω h he
  constructor
  · have hpos : 0 < (ThreePoint.mass ha ω.2).toReal :=
      ENNReal.toReal_pos he.1.ne' he.2.ne
    have hc : (↑(stretch a 0) : ℝ) = lengthFactor a := by simp [stretch]
    change (ThreePoint.sample ha ω.2).1 - _ = _
    rw [h.1,perimeter_scale,ENNReal.toReal_mul,ENNReal.coe_toReal,hc,
      log_mul (lengthFactor_pos a).ne' hpos.ne',mul_add,add_smul,freeHarmonic]
    abel
  · rw [marked_scale,unit_scale (stretch_pos a 0)]
    exact h.2

theorem markedPair_harmonic :
    ∀ᵐ ω ∂tiltedSource ha, WeakHarmonic (markedPair ha ω).1 := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) (tiltedSource ha)
      (ThreePoint.source ha) := by rw [tiltedSource_product]; exact measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae (ThreePoint.harmonic_ae ha)] with ω h
  change WeakHarmonic (ThreePoint.harmonic ha ω.2 - (2/a * log (lengthFactor a)) • oneImage)
  rw [sub_eq_add_neg,← neg_smul]
  exact h.add (weakHarmonic_one.smul _)

theorem marked_field :
    ∀ᵐ ω ∂tiltedSource ha,
      freeBulk B ω + (markedPair ha ω).1 =
        (freeBulk B ω + freeHarmonic ω) + a • logField -
          (2/a * log (perimeter ha ω).toReal) • oneImage ∧
      ThreePoint.underlying (markedPair ha ω).2 = (unit (marked ha ω)).map Shift.rim := by
  filter_upwards [markedPair_exact ha] with ω h
  refine ⟨?_,h.2⟩
  rw [h.1]
  abel

end DiskDet.Semicircle
end
