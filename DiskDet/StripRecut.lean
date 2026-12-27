import DiskDet.StripRecenter

/-! Stationary increments as an identity in the space of continuous paths. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

def recut (b : ℝ) (f : Motion) : Motion where
  toFun t := f (t+b) - f b
  continuous_toFun := (f.continuous.comp (continuous_id.add continuous_const)).sub continuous_const

def rationalEval (f : Motion) (j : ℚ) := f (j:ℝ)

theorem eval_embed : MeasurableEmbedding rationalEval := by
  apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
  intro f g h
  exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))

theorem recut_meas (b : ℝ) : Measurable (recut b) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ (fun i =>
    (continuous_eval_const ((i:ℝ)+b)).measurable.sub (continuous_eval_const b).measurable)

theorem recut_cov (s t b : ℝ) :
    covariance (radial A (s+b) - radial A b) (radial A (t+b) - radial A b) freeSource =
      covariance (radial A s) (radial A t) freeSource := by
  rw [covariance_sub_left (radial_memLp A _) (radial_memLp A _)
      ((radial_memLp A _).sub (radial_memLp A _)),
    covariance_sub_right (radial_memLp A _) (radial_memLp A _) (radial_memLp A _),
    covariance_sub_right (radial_memLp A _) (radial_memLp A _) (radial_memLp A _),
    radial_cov,radial_cov,radial_cov,radial_cov,radial_cov,sub_self,abs_zero,
    add_sub_add_right_eq_sub,add_sub_cancel_right,abs_sub_comm b (t+b),add_sub_cancel_right]
  ring

theorem recut_law (b : ℝ) :
    freeSource.map (recut b ∘ path A) = freeSource.map (path A) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hr := eval_embed.measurable.comp (path_meas A)
  have hs := eval_embed.measurable.comp ((recut_meas b).comp (path_meas A))
  rw [Measure.map_map eval_embed.measurable ((recut_meas b).comp (path_meas A)),
    Measure.map_map eval_embed.measurable (path_meas A)]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => (freeSource.map (rationalEval ∘ path A)).map (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hs,Measure.map_map hm hr]
  let t := fun i : J => (i.val:ℝ)
  let X := fun i => radial A (t i+b) - radial A b
  let Y := fun i => radial A (t i)
  have he : freeSource.map (fun ω i => X i ω) = freeSource.map (fun ω i => Y i ω) :=
    linear_law (X := X) (Y := Y) (fun _ => (radial_meas A _).sub (radial_meas A _))
      (fun _ => radial_meas A _) (fun _ => (radial_memLp A _).sub (radial_memLp A _))
      (fun _ => radial_memLp A _)
      (fun _ => (radial_linear A _).sub (radial_linear A _)) (fun _ => radial_linear A _)
      (fun _ _ => recut_cov A _ _ _)
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr fun i => (modification A (t i+b)).sub
      (modification A b)] with ω h
    exact funext h
  filter_upwards [ae_all_iff.mpr fun i => modification A (t i)] with ω h
  exact funext fun i => (h i).symm

end DiskDet.DiameterGreen.Grid
