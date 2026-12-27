import DiskDet.StripHorizontal

/-! Integrating out the height of the maximum gives the exponential bias. -/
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

def raisePath (f : Motion) (c : ℝ) : Motion where
  toFun t := f t + c
  continuous_toFun := f.continuous.add continuous_const

theorem raise_meas : Measurable (fun z : Motion × ℝ => raisePath z.1 z.2) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i => ((continuous_eval_const (i:ℝ)).measurable.comp
    measurable_fst).add measurable_snd

def peakWeight (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  (Icc (0:ℝ) 1).indicator (fun _ => ENNReal.ofReal (exp (drift a * peakValue A ha ω)))
    (peakTime A ha ω)

theorem peakWeight_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (peakWeight A ha) := by
  have he : peakWeight A ha = (peakTime A ha ⁻¹' Icc 0 1).indicator
      (fun ω => ENNReal.ofReal (exp (drift a * peakValue A ha ω))) := by
    funext ω
    by_cases h : peakTime A ha ω ∈ Icc (0:ℝ) 1 <;> simp [peakWeight,h]
  rw [he]
  exact (measurable_const.mul (peakValue_meas A ha)).exp.ennreal_ofReal.indicator
    ((peakTime_meas A ha) measurableSet_Icc)

def allShifts (d : ℝ) (F : Motion → ℝ≥0∞) (f : Motion) :=
  ∫⁻ c, integrated F (raisePath f c) ∂constantMeasure d

theorem allShifts_meas (d : ℝ) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    Measurable (allShifts d F) :=
  ((integrated_meas hf).comp raise_meas).lintegral_prod_right'

theorem raised_integral (d b : ℝ) {F : Motion → ℝ≥0∞} (hf : Measurable F) (f : Motion) :
    (∫⁻ c, integrated F (raisePath f (c+b)) ∂constantMeasure d) =
      ENNReal.ofReal (exp (d*b)) * allShifts d F f := by
  have h : Measurable (fun c => integrated F (raisePath f c)) :=
    (integrated_meas hf).comp (raise_meas.comp measurable_prodMk_left)
  rw [← lintegral_map h (show Measurable (fun c => c+b) from measurable_id.add_const _),
    Palm.translate,lintegral_smul_measure,smul_eq_mul]
  rfl

theorem radial_palm (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ f, F f ∂radialMeasure A (drift a)) =
      ∫⁻ ω, peakWeight A ha ω * allShifts (drift a) F (centeredPath A ha ω) ∂freeSource := by
  have hm := (integrated_meas hf).indicator window_meas
  rw [← horizontal A ha hf,← absolute_law,lintegral_map hm (absolute_meas A _),
    lintegral_prod (fun z => window.indicator (integrated F) (absolutePath A (drift a) z))
      (hm.comp (absolute_meas A _)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [window_spec A ha] with ω hw
  have hh (c : ℝ) : absolutePath A (drift a) (ω,c) ∈ window ↔ peakTime A ha ω ∈ Icc 0 1 := by
    have h := hw c 0
    rw [show ∀ f, along 0 f = f from fun f => ContinuousMap.ext fun t =>
      congrArg f (add_zero t),sub_zero] at h
    exact h
  by_cases h : peakTime A ha ω ∈ Icc (0:ℝ) 1
  · simp only [peakWeight,indicator_of_mem h,indicator_of_mem ((hh _).mpr h)]
    rw [← raised_integral _ _ hf]
    apply lintegral_congr
    intro c
    have he : absolutePath A (drift a) (ω,c) =
        along (-(peakTime A ha ω)) (raisePath (centeredPath A ha ω) (c+peakValue A ha ω)) := by
      apply ContinuousMap.ext
      intro t
      exact (centered_restore A ha ω t c).symm
    rw [he,integrated_along]
  simp only [peakWeight,indicator_of_notMem h,indicator_of_notMem (mt (hh _).mp h),
    lintegral_zero,zero_mul]

end DiskDet.DiameterGreen.Grid
