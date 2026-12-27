import DiskDet.StripObservableStep

/-! Backward evolution of radial tests while retaining the entire observed history. -/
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

open Joint

def functional (d c b u t : ℝ) (H : Motion → ℝ≥0∞) (z : Motion × Motion) :=
  H z.1 * observable d c b (-z.1 u - z.2 t)

theorem functional_meas (d c b u t : ℝ) {H : Motion → ℝ≥0∞} (hh : Measurable H) :
    Measurable (functional d c b u t H) :=
  (hh.comp measurable_fst).mul ((observable_meas d c b).comp
    (((continuous_eval_const u).measurable.comp measurable_fst).neg.sub
      ((continuous_eval_const t).measurable.comp measurable_snd)))

theorem functional_inner (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hu : 0 < u) (H : Motion → ℝ≥0∞) (hf : f u < 0) :
    (∫⁻ g in stay (-f u), functional (drift a) c b u t H (history u f,g) ∂process A a) /
      openMass A a u f =
      ENNReal.ofReal (step (drift a) c b t) * (H (history u f) *
        observable (drift a) (c/scale c t) (b/scale c t) (-f u)) := by
  have hm : Measurable (fun g : Motion => observable (drift a) c b (-f u - g t)) :=
    (observable_meas _ _ _).comp (measurable_const.sub (continuous_eval_const _).measurable)
  simp only [functional,hist_eval hu.le]
  rw [lintegral_const_mul _ hm,mul_div_assoc,openMass,
    observable_step A ha hb hc ht (neg_pos.mpr hf),mul_left_comm]

theorem history_step (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hu : 0 < u) {H : Motion → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ f, H (history u f) * observable (drift a) c b (-f (u+t)) ∂(rightLaw A ha).toMeasure) =
    ENNReal.ofReal (step (drift a) c b t) *
      ∫⁻ f, H (history u f) * observable (drift a) (c/scale c t) (b/scale c t) (-f u)
        ∂(rightLaw A ha).toMeasure := by
  have h := restart_identity A ha hu (functional_meas (drift a) c b u t hh)
  have hm : Measurable (fun f => H (history u f) *
      observable (drift a) (c/scale c t) (b/scale c t) (-f u)) :=
    (hh.comp (history_meas _)).mul ((observable_meas _ _ _).comp
      (continuous_eval_const _).measurable.neg)
  rw [← lintegral_const_mul _ hm]
  refine Eq.trans (lintegral_congr ?_) (h.trans (lintegral_congr_ae ?_))
  · intro f
    have he : -history u f u - restart u f t = -f (u+t) := by
      rw [hist_eval hu.le]
      simp only [restart,Function.comp_apply,plus,recut,ContinuousMap.coe_mk,abs_of_pos ht]
      ring
    simp only [splitAt,functional,he]
  filter_upwards [right_neg A ha hu] with f hf
  exact functional_inner A ha hb hc ht hu H hf

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
