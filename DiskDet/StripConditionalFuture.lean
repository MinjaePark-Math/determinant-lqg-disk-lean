import DiskDet.StripCutDivision

/-! The conditional future after a positive time is Brownian motion with drift conditioned below the current barrier. -/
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

theorem conditioned_future (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hgc : Continuous (fun f => (G f).toReal)) (hg : ∀ f, G f ≤ 1) :
    (∫ f, (H (history t f)).toReal * (G (restart t f)).toReal ∂(rightLaw A ha).toMeasure) =
      ∫ f, (H (history t f)).toReal *
        ((∫⁻ g in stay (-f t), G g ∂process A a).toReal / (1 - exp (drift a * f t)))
        ∂(rightLaw A ha).toMeasure := by
  have h₁ : Continuous (firstTest a t H G) :=
    ((hc.comp (history_cont t)).mul (hgc.comp (restart_cont t))).mul (alive_cont _ _)
  have h₂ : Continuous (secondTest A a t H G) :=
    (hc.comp (history_cont t)).mul ((reward_cont A ha hg).comp (continuous_eval_const t).neg)
  have b₁ (f) : |firstTest a t H G f| ≤ alive a t f := by
    have hn := alive_nn ha t f
    rw [firstTest,abs_of_nonneg (mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hn)]
    exact mul_le_of_le_one_left hn (mul_le_one₀ (below hh _) ENNReal.toReal_nonneg (below hg _))
  have b₂ (f) : |secondTest A a t H G f| ≤ alive a t f := by
    have hn : 0 ≤ reward A a G (-f t) := ENNReal.toReal_nonneg
    rw [secondTest,abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hn)]
    exact (mul_le_of_le_one_left hn (below hh _)).trans (reward_le A ha hg t f)
  have hx := tendsto_nhds_unique_of_eventuallyEq (quotient_limit A ha ht h₁ b₁)
    (quotient_limit A ha ht h₂ b₂) (Eventually.of_forall fun n =>
      divide_eq A ha ht.le (by positivity : 0 < 1 / ((n:ℝ)+1)) hm hc hh hgm hgc hg)
  refine Eq.trans ?_ (hx.trans ?_)
  · apply integral_congr_ae
    filter_upwards [alive_pos A ha ht] with f hf
    rw [firstTest,mul_div_cancel_right₀ _ hf.ne']
  apply integral_congr_ae
  filter_upwards [right_neg A ha ht] with f hf
  rw [secondTest,alive,kernel,max_eq_left (neg_nonneg.mpr hf.le),neg_mul_neg,mul_div_assoc]
  rfl

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
