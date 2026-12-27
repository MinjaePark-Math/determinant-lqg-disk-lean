import DiskDet.StripScaleTime

/-! A uniform exponential estimate on rescaled intervals, with a separate Gaussian bound for the left endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}


def unitCost (g : Motion) :=
  ⨆ t : Icc (0:ℝ) 1, ENNReal.ofReal (exp (21/2 * |g t.val|))

theorem unitCost_meas : Measurable unitCost := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro t
  apply Continuous.lowerSemicontinuous
  exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
    (continuous_eval_const t.val).abs))

theorem unitCost_int :
    (∫⁻ ω, unitCost (path A ω) ∂freeSource) ≠ ∞ := by
  refine ne_top_of_le_ne_top (allowance_int A) (lintegral_mono_ae ?_)
  filter_upwards [interval_control A] with ω h
  apply iSup_le
  intro t
  exact h _ (by rw [abs_of_nonneg t.property.1]; exact t.property.2)

def segmentCost (d r b : ℝ) (ω : Ω) :=
  ENNReal.ofReal (exp (2*d * path A ω b)) + unitCost (zoomPath r (recut b (path A ω)))

theorem segmentCost_meas (d r b : ℝ) : Measurable (segmentCost A d r b) :=
  (measurable_const.mul (eval_meas A b)).exp.ennreal_ofReal.add
    (unitCost_meas.comp ((zoomPath_meas _).comp ((recut_meas b).comp (path_meas A))))

theorem segmentCost_int (d b : ℝ) (hr : 0 < r) :
    (∫⁻ ω, segmentCost A d r b ω ∂freeSource) ≠ ∞ := by
  have hm : Measurable (fun ω => ENNReal.ofReal (exp (2*d * path A ω b))) :=
    (measurable_const.mul (eval_meas A b)).exp.ennreal_ofReal
  unfold segmentCost
  rw [lintegral_add_left hm]
  apply ENNReal.add_ne_top.mpr
  constructor
  · have h : Integrable (fun ω => exp (2*d * path A ω b)) freeSource :=
      mgf_pos_iff.mp (by rw [mgf_gaussianReal (path_law A b).map_eq]; exact exp_pos _)
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  · have h := congrArg (fun μ => ∫⁻ g, unitCost g ∂μ) (segment_law A hr b)
    dsimp only at h
    rw [lintegral_map unitCost_meas ((zoomPath_meas r).comp ((recut_meas b).comp (path_meas A))),
      lintegral_map unitCost_meas (path_meas A)] at h
    exact h.trans_ne (unitCost_int A)

end DiskDet.DiameterGreen.Grid
