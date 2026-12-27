import DiskDet.StripPrefixTilt

/-! The endpoint under survival is characterized by a reflected Gaussian integral. -/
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

def survive (a x y : ℝ) := process A a (stay (x-y))

theorem survive_eq (ha : a ∈ Ioo (0:ℝ) 2) (x y : ℝ) :
    survive A a x y = ENNReal.ofReal (kernel (drift a) (max (x-y) 0)) := by
  rw [← remain_eq A ha,remain,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem survive_meas (ha : a ∈ Ioo (0:ℝ) 2) (x : ℝ) : Measurable (survive A a x) := by
  simp_rw [funext (survive_eq A ha x)]
  unfold kernel
  fun_prop

def test (a x t : ℝ) (F : ℝ → ℝ≥0∞) (y : ℝ) :=
  factor (drift a) t y * (F y * survive A a x y)

theorem test_meas (ha : a ∈ Ioo (0:ℝ) 2) (x t : ℝ) (hf : Measurable F) :
    Measurable (test A a x t F) :=
  (factor_meas _ _).mul (hf.mul (survive_meas A ha _))

theorem test_zero (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ) (F : ℝ → ℝ≥0∞) {y : ℝ} (hy : x ≤ y) :
    test A a x t F y = 0 := by
  simp [test,survive_eq A ha,max_eq_right (sub_nonpos.mpr hy),kernel]

theorem live_tilt (x a : ℝ) (ht : 0 ≤ t) (hf : Measurable F) :
    (∫⁻ f in live x t, F (f t) ∂process A a) =
      ∫⁻ f in live x t, factor (drift a) t (f t) * F (f t) ∂process A 2 := by
  have h := prefix_tilt A a ht ((hf.comp (continuous_eval_const t).measurable).indicator
    (stay_closed x).measurableSet)
  rw [← lintegral_indicator (live_meas x t),← lintegral_indicator (live_meas x t)]
  refine Eq.trans (lintegral_congr ?_) (h.trans (lintegral_congr ?_))
  · intro f
    simp only [live,Set.indicator,mem_preimage,Function.comp_apply,hist_eval ht]
    rfl
  intro f
  simp only [live,Set.indicator,mem_preimage,Function.comp_apply,hist_eval ht,mul_ite,mul_zero]
  rfl

theorem transition (ha : a ∈ Ioo (0:ℝ) 2) (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : Measurable F) :
    (∫⁻ f in stay x, F (f t) ∂process A a) +
      (∫⁻ y, test A a x t F (2*x-y) ∂gaussianReal 0 (2 * |t|.toNNReal)) =
      ∫⁻ y, test A a x t F y ∂gaussianReal 0 (2 * |t|.toNNReal) := by
  have he := survive_test A a x ht (hf.comp (continuous_eval_const t).measurable)
  simp only [Function.comp_apply,hist_eval ht] at he
  have hu := live_tilt A x a ht (hf.mul (survive_meas A ha x))
  rw [he]
  refine Eq.trans ?_ (absorbed A hx ht (test_meas A ha x t hf) (fun _ hy => test_zero A ha t F hy))
  exact congrArg (fun r => r + _) hu

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
