import DiskDet.StripScalarKernel

/-! Backward integration of one coordinate, retaining earlier observations. -/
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

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

theorem scalar_cond (hc : 0 ≤ c) (ht : 0 < t) (hu : 0 ≤ u)
    {H : Motion → ℝ≥0∞} (hh : Measurable H) (b : ℝ) :
    (∫⁻ f, H (history u f) * weight c b (f (u+t)) ∂process A 2) =
      ENNReal.ofReal (linear c b t) *
        ∫⁻ f, H (history u f) * weight (c/scale c t) (b/scale c t) (f u)
          ∂process A 2 := by
  let J := fun z : Motion × Motion => H z.1 * weight c b (z.1 u + z.2 t)
  have hj : Measurable J := (hh.comp measurable_fst).mul ((weight_meas _ _).comp
    (((continuous_eval_const u).measurable.comp measurable_fst).add
      ((continuous_eval_const t).measurable.comp measurable_snd)))
  have he := lintegral_map hj (split_meas u) (μ := process A 2)
  rw [split_product A 2 hu,lintegral_prod _ hj.aemeasurable,
    lintegral_map hj.lintegral_prod_right' (history_meas u)] at he
  have hm : Measurable (fun f : Motion => H (history u f) *
      weight (c/scale c t) (b/scale c t) (f u)) :=
    (hh.comp (history_meas _)).mul ((weight_meas _ _).comp (continuous_eval_const _).measurable)
  rw [← lintegral_const_mul _ hm]
  refine Eq.trans (lintegral_congr ?_) (he.symm.trans (lintegral_congr ?_))
  · intro f
    have hx : history u f u + restart u f t = f (u+t) := by
      rw [hist_eval hu]
      simp only [restart,Function.comp_apply,plus,recut,ContinuousMap.coe_mk,abs_of_pos ht]
      rw [add_comm t u]
      abel
    simp only [J,splitAt,hx]
  intro f
  have hq : Measurable (fun g : Motion => weight c b (f u + g t)) :=
    (weight_meas _ _).comp (measurable_const.add (continuous_eval_const t).measurable)
  simp only [J,hist_eval hu]
  rw [lintegral_const_mul _ hq,scalar_kernel A hc ht b (f u),mul_left_comm]

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
