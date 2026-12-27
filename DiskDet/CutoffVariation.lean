import DiskDet.ComplexVariation
import DiskDet.TailTransform
import DiskDet.MellinInjective

/-! # Unconditional conformal variation at every positive heat cutoff -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

theorem averaged_mellin_converges {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (averagedHeat hf) s := by
  obtain ⟨d,hd,he⟩ := averaged_decay hf
  exact mellinConvergent_of_isBigO_rpow_exp hd
    ((averaged_continuous (trace_measurable hf)).locallyIntegrableOn measurableSet_Ioi)
      he (averaged_small hf) hs

/-- The trace integrated in logarithmic time from t to infinity. The
difference is exact for any smooth direction and for every t > 0. -/
theorem cutoff_variation {t : ℝ} (ht : 0 < t) :
    (system hf).heatTail t - (system flat).heatTail t = 2 * averagedHeat hf t := by
  let F := fun u => (system hf).heatTail u - (system flat).heatTail u
  let G := fun u => (2 : ℂ) • averagedHeat hf u
  have hF : ContinuousAt F t := ((system hf).heatTail_continuous ht).sub
    ((system flat).heatTail_continuous ht)
  have hG : ContinuousAt G t := continuousAt_const.smul
    ((averaged_continuous (trace_measurable hf)).continuousAt (isOpen_Ioi.mem_nhds ht))
  apply mellin_vertical_eq (p := 2) ht hF hG
  intro s hs
  have hs' : 1 < s.re := by linarith
  have hn : s ≠ 0 := by intro e; rw [e,Complex.zero_re] at hs; norm_num at hs
  have A := (system hf).tail_transform hs'
  have B := (system flat).tail_transform hs'
  refine ⟨_,?_,hasMellin_const_smul (averaged_mellin_converges hf hs') (2:ℂ)⟩
  have h := hasMellin_sub A.1 B.1
  rw [A.2,B.2,← sub_div,heat_mellin_variation hf hs'] at h
  have e : 2*s*mellin (averagedHeat hf) s / s = (2:ℂ) • mellin (averagedHeat hf) s := by
    rw [smul_eq_mul]
    field_simp
  rwa [e] at h

end DiskDet.Sobolev.Spectral

