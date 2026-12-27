import DiskDet.StripFamilyShift

/-! Shifting continuous paths by the covariance with one increment. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

def ramp (p q : ℝ) : Motion where
  toFun t := |q| - |p| - |t-q| + |t-p|
  continuous_toFun := by fun_prop

def moved (p q u : ℝ) (ω : FreeSample) := path A ω - u • ramp p q

theorem moved_meas (p q u : ℝ) : Measurable (moved A p q u) :=
  (path_meas A).sub measurable_const

theorem ramp_cov (t p q : ℝ) :
    covariance (radial A t) (radial A q - radial A p) freeSource = ramp p q t := by
  rw [covariance_sub_right (radial_memLp A t) (radial_memLp A q) (radial_memLp A p),
    radial_cov,radial_cov]
  simp only [ramp,ContinuousMap.coe_mk]
  ring

theorem moved_law (p q u : ℝ) :
    (changeNoise (radial A q - radial A p) u).map (moved A p q u) =
      freeSource.map (path A) := by
  let ev := fun f : Motion => fun j : ℚ => f (j:ℝ)
  have he : MeasurableEmbedding ev := by
    apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
    intro f g h
    exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))
  have h : (ev ∘ path A) =ᵐ[freeSource] (fun ω j => radial A (j:ℝ) ω) := by
    filter_upwards [ae_all_iff.mpr (fun j : ℚ => modification A (j:ℝ))] with ω hw
    exact funext hw
  have hx := family_shift (X := fun j : ℚ => radial A (j:ℝ)) (fun _ => radial_meas A _)
    (fun _ => radial_linear A _) ((radial_meas A q).sub (radial_meas A p))
    ((radial_linear A q).sub (radial_linear A p)) u
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap ev)
    (Measure.map ev) from fun μ => he.comap_map μ)
  rw [Measure.map_map he.measurable (moved_meas A p q u),Measure.map_map he.measurable
    (path_meas A),Measure.map_congr h,← hx]
  apply Measure.map_congr
  filter_upwards [(noise_ac _ _).ae_le h] with ω hw
  funext j
  change path A ω (j:ℝ) - u * ramp p q (j:ℝ) =
    radial A (j:ℝ) ω - u * covariance (radial A (j:ℝ)) (radial A q - radial A p) freeSource
  rw [ramp_cov,show path A ω (j:ℝ) = _ from congrFun hw j]

end DiskDet.DiameterGreen.Grid
