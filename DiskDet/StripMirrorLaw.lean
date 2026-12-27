import DiskDet.StripMirrorTest

/-! The reflection principle for a killed transition, including unbounded nonnegative endpoint tests. -/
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

theorem reflection (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ((process A 2).restrict (live x t)ᶜ).map (fun f => f t) =
      ((process A 2).restrict (live x t)ᶜ).map (fun f => 2*x-f t) := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro G
  have hm := G.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map hm (continuous_eval_const t).measurable,
    lintegral_map hm (measurable_const.sub (continuous_eval_const t).measurable)]
  exact mirror_test A hx ht (F := fun y => (G y : ℝ≥0∞))
    (ENNReal.continuous_coe.comp G.continuous) ENNReal.coe_ne_top
    (fun y => ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound G y))

theorem absorbed (hx : 0 ≤ x) (ht : 0 ≤ t) (hF : Measurable F) (hz : ∀ y, x ≤ y → F y = 0) :
    (∫⁻ f in live x t, F (f t) ∂process A 2) +
      (∫⁻ y, F (2*x-y) ∂gaussianReal 0 (2 * |t|.toNNReal)) =
      ∫⁻ y, F y ∂gaussianReal 0 (2 * |t|.toNNReal) := by
  have hm : Measurable (fun y => F (2*x-y)) := hF.comp (measurable_const.sub measurable_id)
  rw [← white A ht,lintegral_map hF (continuous_eval_const t).measurable,
    lintegral_map hm (continuous_eval_const t).measurable]
  have hr := congrArg (fun μ : Measure ℝ => ∫⁻ y, F y ∂μ) (reflection A hx ht)
  dsimp only at hr
  rw [lintegral_map hF (continuous_eval_const t).measurable,
    lintegral_map hF (measurable_const.sub (continuous_eval_const t).measurable)] at hr
  have he : (∫⁻ f in live x t, F (2*x - f t) ∂process A 2) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (live_meas x t)] with f hf
    exact hz _ (by linarith [(live_iff ht).mp hf t ⟨ht,le_rfl⟩])
  have h := lintegral_add_compl (μ := process A 2) (fun f : Motion => F (2*x-f t))
    (live_meas x t)
  rw [he,zero_add,← hr] at h
  rw [← h,lintegral_add_compl _ (live_meas x t)]

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
