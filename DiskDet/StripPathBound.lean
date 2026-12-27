import DiskDet.StripOscillation

/-! Exponential control of the entire continuous radial path on the central interval. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open scoped ENNReal
namespace Grid
variable (A : SmoothBasis)

variable {x : FreeSample} {m n : ℕ} {t s : ℝ}
variable {A}

theorem first_sample (hx : allowance A x ≠ ∞) (ht : |t| ≤ 1) :
    |sample A x 0 t| ≤ budget A x := by
  have ht' : |t| ≤ ((1:ℕ):ℝ) := by simpa
  have hm := index_mem 0 ht'
  have hh := Finset.mem_Icc.mp hm
  norm_num at hh
  have he : radial A (tm 0 0) x = 0 := by simp [tm,radial]
  have hd (y : ℝ) : |y| = dist y 0 := by rw [Real.dist_eq,sub_zero]
  rw [sample,snap,hd,← he]
  rcases le_total 0 (index 0 t) with h|h
  · simpa only [step,pow_zero,one_mul] using
      grid_distance hx (n := 0) (j := 0) (by norm_num [indices]) h (by omega)
  rw [dist_comm]
  simpa only [step,pow_zero,one_mul] using grid_distance hx hm h (by omega)

theorem all_samples (hx : allowance A x ≠ ∞) (ht : |t| ≤ 1) (n : ℕ) :
    |sample A x n t| ≤ (2-step n) * budget A x := by
  induction n with
  | zero => norm_num [step]; exact first_sample hx ht
  | succ n ih =>
    have hh := path_jump hx n ht
    rw [Real.dist_eq] at hh
    have he : step n = 2 * step (n+1) := by rw [step,step,pow_succ]; ring
    linarith only [abs_sub_abs_le_abs_sub (sample A x (n+1) t) (sample A x n t),hh,ih,
      congrArg (fun r => r * budget A x) he]

theorem path_bound (hx : allowance A x ≠ ∞) (hg : x ∈ conull A) (ht : |t| ≤ 1) :
    |path A x t| ≤ 2 * budget A x := by
  change |((conull A).indicator (fun y => limit A y) x) t| ≤ _
  rw [indicator_of_mem hg]
  refine le_of_tendsto (((conull_good A hg).tends t).abs) (.of_forall fun n =>
    (all_samples hx ht n).trans ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by unfold step; positivity))
    (zero_le_one.trans (budget_one hx))

theorem interval_control (A : SmoothBasis) :
    ∀ᵐ x ∂freeSource, ∀ t, |t| ≤ (1:ℝ) →
      ENNReal.ofReal (exp (21/2 * |path A x t|)) ≤ allowance A x := by
  filter_upwards [conull_ae A,ae_lt_top (allowance_meas A) (allowance_int A)] with x hg hx
  intro t ht
  have h := path_bound hx.ne hg ht
  unfold budget at h
  apply le_trans (b := ENNReal.ofReal (allowance A x).toReal) _ ENNReal.ofReal_toReal_le
  have hp : 0 < (allowance A x).toReal := by
    exact ENNReal.toReal_pos (by unfold allowance; positivity) hx.ne
  exact ENNReal.ofReal_le_ofReal ((le_log_iff_exp_le hp).mp (by linarith))

end Grid
end DiskDet.DiameterGreen
