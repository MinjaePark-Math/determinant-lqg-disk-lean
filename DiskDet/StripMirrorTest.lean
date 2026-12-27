import DiskDet.StripMirrorLimit

/-! Reflection at the barrier on the event of a crossing, proved by bounded convergence. -/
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

theorem start_zero (a : ℝ) : ∀ᵐ f ∂process A a, f 0 = 0 := by
  apply (ae_map_iff (plus_meas.comp (origin_meas A a)).aemeasurable
    (measurableSet_eq_fun (continuous_eval_const (0:ℝ)).measurable measurable_const)).mpr
  filter_upwards [path_zero A] with ω h
  rw [process_eval A _ _ le_rfl,walk,h,mul_zero,add_zero]

theorem test_limit (hx : 0 ≤ x) (ht : 0 ≤ t) {J : ℝ → ℝ → ℝ≥0∞}
    (hj : Continuous (Function.uncurry J)) {c : ℝ≥0∞} (hc : c ≠ ∞) (hb : ∀ y z, J y z ≤ c) :
    Tendsto (fun n => ∫⁻ f, sample x t n J f ∂process A 2) atTop
      (𝓝 (∫⁻ f in (live x t)ᶜ, J x (f t) ∂process A 2)) := by
  rw [← lintegral_indicator (live_meas x t).compl]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => c)
    (fun n => sample_meas _ _ _ hj.measurable)
    (fun n => Eventually.of_forall (sample_le _ _ n hb)) (by simpa using hc) ?_
  filter_upwards [start_zero A 2] with f hf
  exact sample_limit hx ht hf hj

theorem mirror_test (hx : 0 ≤ x) (ht : 0 ≤ t) (hF : Continuous F)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hb : ∀ y, F y ≤ c) :
    (∫⁻ f in (live x t)ᶜ, F (f t) ∂process A 2) =
      ∫⁻ f in (live x t)ᶜ, F (2*x-f t) ∂process A 2 := by
  have h₁ : Continuous (Function.uncurry (fun _ : ℝ => F)) := hF.comp continuous_snd
  have h₂ : Continuous (Function.uncurry (fun y z : ℝ => F (2*y-z))) :=
    hF.comp ((continuous_const.mul continuous_fst).sub continuous_snd)
  apply tendsto_nhds_unique_of_eventuallyEq (test_limit A hx ht h₁ hc (fun _ => hb))
    (test_limit A hx ht h₂ hc (fun _ _ => hb _))
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [sample_sum A x t n h₁.measurable,sample_sum A x t n h₂.measurable]
  apply tsum_congr
  intro k
  split
  · rename_i hk
    exact first_reflect A x hk hF.measurable
  rfl

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
