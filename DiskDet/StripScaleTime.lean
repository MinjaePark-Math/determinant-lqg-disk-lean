import DiskDet.StripRecut
import DiskDet.StripPeakMass

/-! Brownian scaling on the whole continuous path space. -/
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


def zoomPath (r : ℝ) (f : Motion) : Motion where
  toFun t := r⁻¹ * f (r^2 * t)
  continuous_toFun := continuous_const.mul (f.continuous.comp (continuous_const.mul continuous_id))

theorem zoomPath_meas (r : ℝ) : Measurable (zoomPath r) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i =>
    measurable_const.mul (continuous_eval_const (r^2 * (i:ℝ))).measurable

theorem zoom_cov (hr : 0 < r) (s t : ℝ) :
    covariance (r⁻¹ • radial A (r^2*s)) (r⁻¹ • radial A (r^2*t)) freeSource =
      covariance (radial A s) (radial A t) freeSource := by
  rw [covariance_smul_left,covariance_smul_right,radial_cov,radial_cov,← mul_sub,
    abs_mul,abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos hr)]
  field_simp

theorem zoomPath_law (hr : 0 < r) :
    freeSource.map (zoomPath r ∘ path A) = freeSource.map (path A) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hj := eval_embed.measurable.comp (path_meas A)
  have hs := eval_embed.measurable.comp ((zoomPath_meas r).comp (path_meas A))
  rw [Measure.map_map eval_embed.measurable ((zoomPath_meas r).comp (path_meas A)),
    Measure.map_map eval_embed.measurable (path_meas A)]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => (freeSource.map (rationalEval ∘ path A)).map (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hs,Measure.map_map hm hj]
  let t := fun i : J => (i.val:ℝ)
  let X := fun i => r⁻¹ • radial A (r^2 * t i)
  let Y := fun i => radial A (t i)
  have he : freeSource.map (fun ω i => X i ω) = freeSource.map (fun ω i => Y i ω) :=
    linear_law (X := X) (Y := Y) (fun _ => (measurable_const (a := r⁻¹)).smul (radial_meas A _))
      (fun _ => radial_meas A _) (fun _ => (radial_memLp A _).const_smul r⁻¹)
      (fun _ => radial_memLp A _)
      (fun _ => (radial_linear A _).smul r⁻¹) (fun _ => radial_linear A _)
      (fun _ _ => zoom_cov A hr _ _)
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr fun i => modification A (r^2 * t i)] with ω h
    exact funext fun i => congrArg (r⁻¹ * ·) (h i)
  filter_upwards [ae_all_iff.mpr fun i => modification A (t i)] with ω h
  exact funext fun i => (h i).symm

theorem segment_law (hr : 0 < r) (b : ℝ) :
    freeSource.map (zoomPath r ∘ recut b ∘ path A) = freeSource.map (path A) := by
  rw [← Measure.map_map (zoomPath_meas _) ((recut_meas b).comp (path_meas A)),
    recut_law,Measure.map_map (zoomPath_meas _) (path_meas A),zoomPath_law _ hr]

end DiskDet.DiameterGreen.Grid
