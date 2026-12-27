import DiskDet.StripMirrorLaw

/-! Removing the drift from a finite segment of the Brownian path. -/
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

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Mirror
variable {F : ℝ → ℝ≥0∞} {s : ℝ}

def factor (d t y : ℝ) := ENNReal.ofReal (exp (-d*y/2 - d^2*t/4))

theorem factor_meas (d t : ℝ) : Measurable (factor d t) := by
  unfold factor
  fun_prop

theorem prefix_move (a : ℝ) (ht : 0 ≤ t) (ω : Ω) :
    history t ((plus ∘ sink a) (moved A 0 t (-drift a/2) ω)) =
      history t ((plus ∘ origin A 2) ω) := by
  apply ContinuousMap.ext
  intro r
  have hm : 0 ≤ min |r| t := le_min (abs_nonneg _) ht
  have hs : min |r| t - t ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
  simp only [history,plus,sink,level,origin,height,Function.comp_apply,moved,ramp,
    ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    abs_of_nonneg hm,abs_of_nonneg ht,abs_zero,sub_zero,abs_of_nonpos hs,drift_zero]
  ring

theorem prefix_tilt (a : ℝ) (ht : 0 ≤ t) {H : Motion → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ f, H (history t f) ∂process A a) =
      ∫⁻ f, factor (drift a) t (f t) * H (history t f) ∂process A 2 := by
  let u := -drift a/2
  let J := fun g => H (history t ((plus ∘ sink a) g))
  have hj : Measurable J := hh.comp ((history_meas _).comp (plus_meas.comp (sink_meas a)))
  have hd : Measurable (HalfPlane.tilt u (2*|t|) ∘ radial A t) :=
    ((measurable_const.mul (radial_meas A t)).sub measurable_const).exp.ennreal_ofReal
  have hu : Measurable (fun ω => J (moved A 0 t u ω)) := hj.comp (moved_meas A _ _ _)
  have hm := hh.comp (history_meas t)
  have hr : Measurable (fun f : Motion => factor (drift a) t (f t) * H (history t f)) :=
    ((factor_meas _ _).comp (continuous_eval_const _).measurable).mul hm
  have he : process A a = (freeSource.map (path A)).map (plus ∘ sink a) :=
    (Measure.map_map (plus_meas.comp (sink_meas a)) (path_meas A)).symm
  have hh' : Measurable (fun f => H (history t f)) := hm
  rw [he,lintegral_map hh' (plus_meas.comp (sink_meas a)),← moved_law A 0 t u,
    lintegral_map hj (moved_meas A 0 t u),changeNoise,increment_variance,sub_zero,
    show radial A 0 = 0 from sub_self _,sub_zero,
    lintegral_withDensity_eq_lintegral_mul _ hd hu,process,
    lintegral_map hr (plus_meas.comp (origin_meas A 2))]
  apply lintegral_congr_ae
  filter_upwards [modification A t] with ω h
  change path A ω t = _ at h
  change HalfPlane.tilt (-drift a/2) (2*|t|) (radial A t ω) * H (history t ((plus ∘ sink a)
    (moved A 0 t (-drift a/2) ω))) = _
  rw [prefix_move A a ht,process_eval A 2 ω ht,walk,drift_zero,neg_zero,zero_mul,add_zero,h,factor,HalfPlane.tilt,
    abs_of_nonneg ht]
  congr 3
  ring

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
