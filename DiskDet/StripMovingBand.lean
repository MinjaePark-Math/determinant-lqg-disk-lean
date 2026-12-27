import DiskDet.StripMovingMarkedLaw

/-! A logarithmic length window of unit width cancels the additive-coordinate density. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

def level (a : ℝ) (m : ℝ≥0∞) := 2/a * log m.toReal

def band (a q : ℝ) (m : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (q * level a m)) *
    (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ≥0∞)) (level a m)

theorem level_meas (a : ℝ) : Measurable (level a) := by unfold level; fun_prop

theorem band_meas (a q : ℝ) : Measurable (band a q) :=
  (measurable_const.mul (level_meas a)).exp.ennreal_ofReal.mul
    ((measurable_const.indicator measurableSet_Icc).comp (level_meas a))

theorem level_scale (h : 0 < a) {m : ℝ≥0∞} (hm : 0 < m) (ht : m ≠ ∞) (d : ℝ) :
    level a (Palm.stretch a d * m) = d + level a m := by
  rw [level,level,ENNReal.toReal_mul,Palm.stretch,ENNReal.toReal_ofReal (exp_pos _).le,
    log_mul (exp_pos _).ne' (ENNReal.toReal_pos hm.ne' ht).ne',log_exp]
  field_simp

theorem band_integral (h : 0 < a) (q : ℝ) {m : ℝ≥0∞} (hm : 0 < m) (ht : m ≠ ∞) :
    (∫⁻ d, band a q (Palm.stretch a d * m) ∂constantMeasure q) =
      ENNReal.ofReal (m.toReal ^ (2*q/a)) := by
  have he (d : ℝ) : ENNReal.ofReal (exp (-q*d)) * band a q (Palm.stretch a d * m) =
      ENNReal.ofReal (m.toReal ^ (2*q/a)) *
        (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ≥0∞)) (d + level a m) := by
    rw [band,level_scale h hm ht,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,Real.rpow_def_of_pos (ENNReal.toReal_pos hm.ne' ht)]
    congr 3
    unfold level
    ring
  have hd : Measurable (fun d => band a q (Palm.stretch a d * m)) := by
    apply (band_meas a q).comp
    unfold Palm.stretch
    fun_prop
  rw [constantMeasure,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hd]
  simp only [Pi.mul_apply,he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right_eq_self,
    lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,
    one_mul,mul_one]

theorem effective_charge (a : ℝ) : Palm.charge a = drift a - a/2 := by
  unfold Palm.charge boundaryCharge drift
  ring

theorem third_exponent (h : 0 < a) : 2*Palm.charge a/a = 4/a^2 - 2 := by
  rw [effective_charge,drift]
  field_simp
  ring

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
