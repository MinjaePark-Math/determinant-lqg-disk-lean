import DiskDet.SemicircleDisintegrate
import DiskDet.SemicircleBiasedSplit

/-! # Joint field and length disintegration for three insertions
We integrate the additive constant with its three-insertion density.
The normalized law in each positive perimeter fiber uses the actual
semicircle mass. Identifying the disk from independent sampling and
a conformal change of coordinates is a separate question. -/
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

open ModeChange (boundaryCharge)

def variablePerimeter (z : ℝ × H0) : ℝ × H0 × Measure Boundary :=
  (z.1,insertedField ha B z.2 + (2/a * log z.1) • oneImage,
    ENNReal.ofReal z.1 • insertedLength ha B z.2)

theorem variablePerimeter_meas : Measurable (variablePerimeter ha B) := by
  have hm : Measurable (fun z : ℝ × H0 => ENNReal.ofReal z.1 • insertedLength ha B z.2) := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [Measure.smul_apply,smul_eq_mul]
    exact measurable_fst.ennreal_ofReal.mul ((Measure.measurable_coe ht).comp
      ((insertedLength_meas ha B).comp measurable_snd))
  exact measurable_fst.prodMk ((((insertedField_meas ha B).comp measurable_snd).add
    ((measurable_const.mul measurable_fst.log).smul measurable_const)).prodMk hm)

def withConstant (h : H0) (c : ℝ) : ℝ × H0 × Measure Boundary :=
  ((fieldRaw ha B h univ).toReal * exp (a/2*c),h + a • logField + c • oneImage,
    ENNReal.ofReal (exp (a/2*c)) • fieldRaw ha B h)

theorem withConstant_meas : Measurable (Function.uncurry (withConstant ha B)) := by
  have he : Measurable (fun z : H0 × ℝ => exp (a/2*z.2)) :=
    (measurable_const.mul measurable_snd).exp
  have hm : Measurable (fun z : H0 × ℝ => ENNReal.ofReal (exp (a/2*z.2)) • fieldRaw ha B z.1) := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [Measure.smul_apply,smul_eq_mul]
    exact he.ennreal_ofReal.mul ((Measure.measurable_coe ht).comp
      ((fieldRaw_meas ha B).comp measurable_fst))
  exact ((((Measure.measurable_coe MeasurableSet.univ).comp
    ((fieldRaw_meas ha B).comp measurable_fst)).ennreal_toReal.mul he)).prodMk
    (((measurable_fst.add measurable_const).add (measurable_snd.smul measurable_const)).prodMk hm)

theorem path_exact :
    ∀ᵐ h ∂(centeredLaw B 1 1).toMeasure, ∀ c,
      withConstant ha B h c =
        variablePerimeter ha B ((fieldRaw ha B h univ).toReal * exp (a/2*c),h) := by
  filter_upwards [field_perimeter ha B] with h hm c
  have hp := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have he : (2/a) * log ((fieldRaw ha B h univ).toReal * exp (a/2*c)) =
      (2/a) * log (fieldRaw ha B h univ).toReal + c := by
    have hn := ha.1.ne'
    rw [log_mul hp.ne' (exp_pos _).ne',log_exp,mul_add]
    field_simp
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [withConstant,variablePerimeter,insertedField,he,add_smul]
    abel
  · simp only [withConstant,variablePerimeter,insertedLength,unit,smul_smul]
    rw [ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal hm.2.ne,mul_comm (fieldRaw ha B h univ),
      mul_assoc,ENNReal.mul_inv_cancel hm.1.ne' hm.2.ne,mul_one]

theorem three_point_disintegration {f : ℝ × H0 × Measure Boundary → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ h, ∫⁻ c : ℝ, ENNReal.ofReal (exp ((3*a/2-boundaryCharge a)*c)) *
      f (withConstant ha B h c) ∂volume ∂(centeredLaw B 1 1).toMeasure) =
    ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (2/a * L ^ (1-4/a^2)) *
      (biasMass ha B * ∫⁻ h, f (variablePerimeter ha B (L,h)) ∂biasedLaw ha B) := by
  refine Eq.trans ?_ (field_disintegration ha B (hf.comp (variablePerimeter_meas ha B)))
  apply lintegral_congr_ae
  filter_upwards [path_exact ha B] with h he
  apply lintegral_congr
  intro c
  rw [he]
  rfl

theorem unit_perimeter_sample :
    ∀ᵐ ω ∂tiltedSource ha,
      variablePerimeter ha B (1,freeBulk B ω + freeHarmonic ω) =
        (1,freeBulk B ω + (markedPair ha ω).1,unit (marked ha ω)) := by
  filter_upwards [inserted_exact ha B] with ω h
  simp only [variablePerimeter,log_one,mul_zero,zero_smul,add_zero,
    ENNReal.ofReal_one,one_smul,h.1,h.2.1]


end DiskDet.Semicircle
end
