import DiskDet.StripRadialPalm
import DiskDet.StripPathBound

/-! The law seen from the maximum has positive finite mass near criticality. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

variable {a : ℝ}

def peakMass (ha : a ∈ Ioo (0:ℝ) 2) := ∫⁻ ω, peakWeight A ha ω ∂freeSource

theorem peakMass_ne (ha : a ∈ Ioo (0:ℝ) 2) : peakMass A ha ≠ 0 := by
  intro he
  have hz := (lintegral_eq_zero_iff (peakWeight_meas A ha)).mp he
  have hp := radial_palm A ha (measurable_const (a := (1:ℝ≥0∞)))
  have hu : (radialMeasure A (drift a)) univ = 0 := by
    rw [lintegral_const,one_mul] at hp
    refine hp.trans (Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) lintegral_zero)
    filter_upwards [hz] with ω h
    change peakWeight A ha ω = 0 at h
    rw [h,zero_mul]
  rw [← absolute_law,Measure.map_apply (absolute_meas A _) MeasurableSet.univ,
    preimage_univ,Measure.prod_apply MeasurableSet.univ] at hu
  simp only [preimage_univ,lintegral_const,measure_univ,mul_one] at hu
  have hv : (volume : Measure ℝ) ≪ constantMeasure (drift a) :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have hv' := hv (measure_mono_null (subset_univ (Icc (0:ℝ) 1)) hu)
  rw [Real.volume_Icc] at hv'
  norm_num at hv'

theorem peakMass_finite (ha : a ∈ Ioo (0:ℝ) 2) (hl : 1 ≤ a) : peakMass A ha ≠ ∞ := by
  have hd : drift a ≤ 21/2 := by
    have hh : 2/a ≤ 2 := (div_le_iff₀ ha.1).mpr (by linarith)
    unfold drift
    linarith
  refine ne_top_of_le_ne_top (allowance_int A) (lintegral_mono_ae ?_)
  filter_upwards [interval_control A] with ω hw
  by_cases h : peakTime A ha ω ∈ Icc (0:ℝ) 1
  · rw [peakWeight,indicator_of_mem h]
    have hb := hw (peakTime A ha ω) (by rw [abs_of_nonneg h.1]; exact h.2)
    refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) hb
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (drift_pos ha).le)
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    rw [peakValue,height]
    exact (sub_le_self _ (mul_nonneg (drift_pos ha).le (abs_nonneg _))).trans (le_abs_self _)
  rw [peakWeight,indicator_of_notMem h]
  exact zero_le _

end DiskDet.DiameterGreen.Grid
