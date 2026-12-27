import DiskDet.StripIntegral
import DiskDet.Loops

/-! Sampling on the line and dilation of the Lebesgue integral. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Sampling
open TripleAction.Strip.Radius CriticalLength
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

local notation "density" => gaussianPDF 0 1
local notation "prob" => gaussianReal 0 1

def reweight (F : S × ℝ → ℝ≥0∞) (z : S × ℝ) := F z / density z.2

theorem reweight_meas {F : S × ℝ → ℝ≥0∞} (hf : Measurable F) : Measurable (reweight F) :=
  hf.div ((measurable_gaussianPDF 0 1).comp measurable_snd)

theorem reweight_total {F : S × ℝ → ℝ≥0∞} (hf : Measurable F) :
    total prob (reweight F) = total volume F := by
  funext x
  have hh : Measurable (fun t => reweight F (x,t)) := (reweight_meas hf).comp measurable_prodMk_left
  rw [total,gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hh]
  exact lintegral_congr fun t => ENNReal.mul_div_cancel
    (gaussianPDF_pos 0 one_ne_zero t).ne' gaussianPDF_ne_top

theorem line_law {F G : S × ℝ → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G)
    (hl : Same P F G {x | x ≠ 0}) :
    P.map (total volume F) = P.map (total volume G) := by
  have he : ∀ᵐ t ∂prob, t ≠ 0 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    change ∀ᵐ t : ℝ ∂volume, t ≠ 0
    rw [ae_iff]
    exact measure_mono_null (t := {(0:ℝ)}) (fun _ h => not_not.mp h) (measure_singleton _)
  rw [← reweight_total hf,← reweight_total hg]
  exact nonnegative_law (reweight_meas hf) (reweight_meas hg) (E := {t | t ≠ 0}) he
    (transport hf hg hl (fun t y => y / density t) (fun _ => measurable_id.div_const _))

theorem dilation {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ENNReal.ofReal b * F (b*x)) = ∫⁻ t, F t := by
  have hm : Measurable (fun x => b*x) := measurable_const.mul measurable_id
  have he : (volume : Measure ℝ).map (fun t => b*t) = ENNReal.ofReal b⁻¹ • volume := by
    ext E hE
    rw [Measure.map_apply hm hE,Real.volume_preimage_mul_left hb.ne',abs_of_pos (inv_pos.mpr hb)]
    rfl
  rw [lintegral_const_mul _ (show Measurable (fun x => F (b*x)) from hf.comp hm),
    ← lintegral_map hf hm,he,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hb.le,mul_inv_cancel₀ hb.ne',ENNReal.ofReal_one,one_mul]

end DiskDet.DiameterGreen.Sampling
