import DiskDet.SemicircleBoundary
import DiskDet.ThreePointEnsemble

/-! # Three marked insertions and the perimeter bias

We keep the deterministic length factor in the raw mass. It cancels
from the normalized measure and the tilt, but changes the field constant.
For a² < 2 the input length is the proved limit of the semicircle scheme.
-/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open Barrier PerimeterDimension Sobolev.Change
open scoped NNReal
variable {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2)

def marked (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) : Measure Boundary :=
  Insert.rawLength a (lengthLimit ha ω)

def perimeter (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) := marked ha ω univ

def powerMass (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  (perimeter ha ω).toReal ^ (4/a^2 - 2 : ℝ)

def tiltedSource (ha : a ∈ Ioo (0:ℝ) 2) : Measure Ω :=
  freeSource.withDensity (DiskDet.Boundary.normalize freeSource
    (fun ω => ENNReal.ofReal (powerMass ha ω)))

theorem marked_meas : Measurable (marked ha) :=
  (Insert.raw_meas a).comp (lengthLimit_meas ha)

theorem marked_scale (ω : Ω) :
    marked ha ω = (↑(stretch a 0) : ℝ≥0∞) • Insert.rawLength a (Shift.circle ha ω.2) :=
  withDensity_smul_measure _ _

theorem perimeter_scale (ω : Ω) :
    perimeter ha ω = (↑(stretch a 0) : ℝ≥0∞) * ThreePoint.mass ha ω.2 := by
  rw [perimeter,marked_scale,Measure.smul_apply,smul_eq_mul]
  rfl

theorem perimeter_bounds :
    ∀ᵐ ω ∂freeSource, 0 < perimeter ha ω ∧ perimeter ha ω < ⊤ := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  filter_upwards [hm.quasiMeasurePreserving.ae (Shift.circle_perimeter ha)] with ω h
  rw [perimeter_scale]
  exact ⟨ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (stretch_pos a 0).ne') h.1.ne',
    ENNReal.mul_lt_top ENNReal.coe_lt_top h.2⟩

theorem marked_geometry :
    ∀ᵐ ω ∂freeSource, (marked ha ω).support = univ ∧ NoAtoms (marked ha ω) ∧
      IsProbabilityMeasure (unit (marked ha ω)) ∧
      fullMassDimension (unit (marked ha ω)) = ENNReal.ofReal (1-a^2/4) := by
  filter_upwards [perimeter_bounds ha,length_properties ha] with ω hp h
  letI := h.2.1
  obtain ⟨_,_,hs,hn,hu,hd⟩ := Insert.length_properties a (lengthLimit ha ω) h.1 ⟨hp.2⟩
  exact ⟨hs,hn,hu,hd.trans ((unit_dim _).symm.trans h.2.2.2.2)⟩

theorem powerMass_eq (ω : Ω) :
    powerMass ha ω = lengthFactor a ^ (4/a^2 - 2 : ℝ) *
      Insert.moment a (Shift.circle ha) ω.2 := by
  rw [powerMass,perimeter_scale,ENNReal.toReal_mul,ENNReal.coe_toReal,
    Real.mul_rpow (NNReal.coe_nonneg _) ENNReal.toReal_nonneg]
  simp only [stretch,exp_zero,mul_one]
  rfl

theorem powerMass_integrable : Integrable (powerMass ha) freeSource := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hi := Shift.circle_moment ha
  exact (((hm.integrable_comp hi.1).mpr hi).const_mul
    (lengthFactor a ^ (4/a^2 - 2 : ℝ))).congr (ae_of_all _ fun ω => (powerMass_eq ha ω).symm)

theorem powerMass_mean : 0 < ∫ ω, powerMass ha ω ∂freeSource := by
  have hp : ∀ᵐ ω ∂freeSource, 0 < powerMass ha ω := (perimeter_bounds ha).mono fun ω h =>
    Real.rpow_pos_of_pos (ENNReal.toReal_pos h.1.ne' h.2.ne) _
  have hn := hp.mono fun _ h => h.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (powerMass_integrable ha)).mp h.symm
  obtain ⟨ω,hω,he⟩ := (hp.and hz).exists
  exact hω.ne' he

theorem tilt_eq (ω : Ω) :
    DiskDet.Boundary.normalize freeSource (fun p => ENNReal.ofReal (powerMass ha p)) ω =
      DiskDet.Boundary.normalize Pstd
        (fun x => ENNReal.ofReal (Insert.moment a (Shift.circle ha) x)) ω.2 := by
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have hi := (Insert.moment_meas a (Shift.circle_meas ha)).ennreal_ofReal
  have hp := Real.rpow_pos_of_pos (lengthFactor_pos a) (4/a^2 - 2 : ℝ)
  simp only [DiskDet.Boundary.normalize,powerMass_eq,ENNReal.ofReal_mul hp.le]
  have hi' : Measurable (fun ω : Ω => ENNReal.ofReal (Insert.moment a (Shift.circle ha) ω.2)) :=
    hi.comp measurable_snd
  rw [lintegral_const_mul _ hi',hm.lintegral_comp hi]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- The actual mass tilt leaves all bulk coordinates independent and standard. -/
theorem tiltedSource_product : tiltedSource ha = (Pstd).prod (ThreePoint.source ha) := by
  have hi := (Insert.moment_meas a (Shift.circle_meas ha)).ennreal_ofReal
  have hm : Measurable (DiskDet.Boundary.normalize Pstd
      (fun x => ENNReal.ofReal (Insert.moment a (Shift.circle ha) x))) :=
    hi.div measurable_const
  rw [tiltedSource,ThreePoint.source,Insert.biasLaw,prod_withDensity_right hm]
  exact congrArg (fun f => freeSource.withDensity f) (funext (tilt_eq ha))

theorem tiltedSource_probability : IsProbabilityMeasure (tiltedSource ha) := by
  rw [tiltedSource_product]
  infer_instance

end DiskDet.Semicircle
end
