import DiskDet.SemicircleDiagonal
import DiskDet.SemicircleWeak
import DiskDet.ModeChangeParameters

/-! # Half-plane length with the background-charge correction

In the Cayley chart the transformed field has semicircle average
X_r(x) - Q avg_x,r correction. Lebesgue length and the factor r^(a²/4)
are used here, without a variance counterterm in the definition.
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

open DiskDet.ModeChange (boundaryCharge)
variable (B : SmoothBasis) (x : ℝ) {a r : ℝ}

def jointAverage (B : SmoothBasis) (r : ℝ) (p : ℝ × Ω) :=
  bulkPath B r (p.1,p.2.1) + sampleMean r (p.1,p.2.2)

theorem jointAverage_meas (hr : 0 < r) : Measurable (jointAverage B r) :=
  ((bulkPath_meas B r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    ((measurable_sampleMean hr).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem jointAverage_ae (hr : 0 < r) :
    (fun ω => jointAverage B r (x,ω)) =ᵐ[freeSource] fullMean B x r := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (bulk_ae_readout B x hr),
    Measure.quasiMeasurePreserving_snd.ae (sampleMean_ae x hr)] with ω hb hh
  exact congrArg₂ (· + ·) hb.symm hh.symm

theorem fullDensity_eq (hr : 0 < r) (a : ℝ) (ω : Ω) :
    fullDensity B a r (x,ω) =
      exp (a/2 * jointAverage B r (x,ω) - a^2/8 * fullVariance x hr) := by
  simp only [fullDensity,bulkDensity,sampleDensity,jointAverage,fullVariance,bulk_sq B x hr,
    ← exp_add]
  congr 1
  ring

def lengthDensity (B : SmoothBasis) (a r : ℝ) (p : ℝ × Ω) :=
  r ^ (a^2/4) * exp (a/2 * (jointAverage B r p - boundaryCharge a * avg p.1 r correction))

theorem lengthDensity_meas (hr : 0 < r) (a : ℝ) : Measurable (lengthDensity B a r) := by
  have hm : Measurable (fun p : ℝ × Ω => avg p.1 r correction) :=
    avg_meas measurable_fst r (f := fun _ => correction) (correction_cont.measurable.comp measurable_snd)
  exact measurable_const.mul (measurable_const.mul ((jointAverage_meas B hr).sub
    (measurable_const.mul hm))).exp

theorem lengthDensity_ae (hr : 0 < r) (a : ℝ) :
    (fun ω => lengthDensity B a r (x,ω)) =ᵐ[freeSource]
      (fun ω => r ^ (a^2/4) * exp (a/2 * (fullMean B x r ω - boundaryCharge a * avg x r correction))) := by
  filter_upwards [jointAverage_ae B x hr] with ω h
  unfold lengthDensity
  rw [h]

theorem correction_jac :
    exp (-correction x) = 2 * π * jac x := by
  have h : ‖(x:ℂ) + Complex.I‖^2 = 1+x^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    ring
  rw [correction_eq (by simp),neg_sub,exp_sub,exp_log (by norm_num : (0:ℝ) < 2),
    show 2 * log ‖(x:ℂ)+Complex.I‖ = log (1+x^2) by
      rw [← h,log_pow]; norm_num,exp_log (by positivity)]
  unfold jac
  field_simp

def lengthFactor (a : ℝ) := (2 * π) * exp (a^2/8 * varianceOffset)

theorem lengthFactor_pos (a : ℝ) : 0 < lengthFactor a := by
  unfold lengthFactor
  positivity

theorem length_ratio (ha : 0 < a) (hr : 0 < r) (ω : Ω) :
    lengthDensity B a r (x,ω) =
      (lengthFactor a * exp (correction x - avg x r correction)) *
        (jac x * fullDensity B a r (x,ω)) := by
  rw [lengthDensity,fullDensity_eq B x hr,lengthFactor,full_variance_formula,
    Real.rpow_def_of_pos hr,boundaryCharge]
  change exp (log r * (a^2/4)) * exp (a/2 * (jointAverage B r (x,ω) -
      (2/a + a/2) * avg x r correction)) = _
  rw [show ∀ u v w : ℝ, 2*π*u*v*(jac x*w) = 2*π*jac x*u*v*w by intros; ring,
    ← correction_jac]
  simp only [← exp_add]
  congr 1
  field_simp
  ring

theorem length_bounds (ha : 0 < a) (hr : 0 < r) (ω : Ω) :
    (lengthFactor a * exp (-2*r)) * (jac x * fullDensity B a r (x,ω)) ≤ lengthDensity B a r (x,ω) ∧
    lengthDensity B a r (x,ω) ≤ (lengthFactor a * exp (2*r)) * (jac x * fullDensity B a r (x,ω)) := by
  rw [length_ratio B x ha hr]
  have h := abs_le.mp (correction_error x hr)
  have hj := (mul_pos (jac_pos x) (fullDensity_pos B a r (x,ω))).le
  have hp := (lengthFactor_pos a).le
  constructor
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hp) hj
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hp) hj

end DiskDet.Semicircle
end
