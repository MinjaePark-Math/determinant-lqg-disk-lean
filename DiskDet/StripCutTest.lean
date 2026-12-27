import DiskDet.StripWeakUniform

/-! Grid tests evaluated against a fresh independent path converge under weak conditioning. -/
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

variable {G H : Motion → ℝ≥0∞}

def pay (a : ℝ) (n : ℕ) (t : ℝ) (H G : Motion → ℝ≥0∞) (f : Motion) :=
  H f * ∫⁻ g in safe n (-f t), G g ∂process A a

theorem pay_meas (a : ℝ) (n : ℕ) (t : ℝ) (hh : Measurable H) (hg : Measurable G) :
    Measurable (pay A a n t H G) :=
  hh.mul (integrate_meas A a n t (hg.comp measurable_snd))

theorem pay_le (a : ℝ) (n : ℕ) (t : ℝ) (hh : ∀ f, H f ≤ 1) (hg : ∀ f, G f ≤ 1) :
    ∀ f, pay A a n t H G f ≤ 1 :=
  fun f => mul_le_one' (hh f) ((test_bound hg _ _).trans prob_le_one)

def settled (a t : ℝ) (H G : Motion → ℝ≥0∞) (f : Motion) :=
  (H f).toReal * reward A a G (-f t)

theorem settled_norm (a t : ℝ) (hh : ∀ f, H f ≤ 1) (hg : ∀ f, G f ≤ 1) (f : Motion) :
    ‖settled A a t H G f‖ ≤ 1 := by
  have h : reward A a G (-f t) ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (test_bound hg _ _)).trans measureReal_le_one
  have hr : 0 ≤ reward A a G (-f t) := ENNReal.toReal_nonneg
  rw [settled,Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hr)]
  exact mul_le_one₀ (below hh _) hr h

theorem pay_uniform (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ)
    (hh : ∀ f, H f ≤ 1) (hg : ∀ f, G f ≤ 1) :
    TendstoUniformly (fun n f => (pay A a n t H G f).toReal) (settled A a t H G) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp (reward_uniform A ha hg) ε he] with n hn f
  rw [pay,ENNReal.toReal_mul,settled,Real.dist_eq,← mul_sub,abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (below hh f))
  exact (Real.dist_eq _ _).symm.trans_lt (hn (-f t))

def rightLaw (ha : a ∈ Ioo (0:ℝ) 2) := (centeredLaw A ha).map plus_meas.aemeasurable

theorem pay_limit (ha : a ∈ Ioo (0:ℝ) 2) (t : ℝ)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hg : ∀ f, G f ≤ 1) :
    Tendsto (fun n => (∫⁻ f, pay A a n t H G f ∂(conditioned A ha n).toMeasure).toReal)
      atTop (𝓝 (∫ f, settled A a t H G f ∂(rightLaw A ha).toMeasure)) := by
  exact weak_uniform (conditioned_limit A ha) (fun n => pay_meas A a n t hm hgm)
    (fun n => pay_le A a n t hh hg) (hc.mul ((reward_cont A ha hg).comp
      (continuous_eval_const t).neg)) (settled_norm A a t hh hg) (pay_uniform A ha t hh hg)

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
