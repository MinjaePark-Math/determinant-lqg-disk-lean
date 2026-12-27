import DiskDet.StripCrossingSum

/-! Uniform overshoot control on every compact time interval for a continuous path. -/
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

theorem walk_cont (d : ℝ) (f : Motion) : Continuous (walk d f) :=
  f.continuous.add (continuous_const.mul continuous_id)

theorem time_whole (n m : ℕ) : time n (m*(n+1)) = m := by
  rw [time,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel_right₀ _ (by positivity)]

theorem initial (hf : f 0 = 0) (hx : 0 ≤ x) (h : f ∈ first d x n k) : 0 < k := by
  by_contra! he
  have hh := h.1
  rw [Nat.eq_zero_of_le_zero he] at hh
  simp only [walk,time,Nat.cast_zero,zero_div,hf,mul_zero,add_zero] at hh
  exact hx.not_gt hh

theorem early (m : ℕ) (hm : x < walk d f m) (h : f ∈ first d x n k) :
    time n k ≤ m := by
  have hb : k ≤ m*(n+1) := le_of_not_gt fun hk =>
    hm.not_ge (by simpa only [time_whole] using h.2 _ hk)
  exact ((time_mono n).monotone hb).trans_eq (time_whole n m)

theorem first_exists (m : ℕ) (hm : x < walk d f m) (n : ℕ) :
    ∃ k, f ∈ first d x n k := by
  rw [← mem_iUnion,← hit_union]
  exact ⟨m*(n+1),by rwa [time_whole]⟩

theorem step_dist (n k : ℕ) :
    dist (time n (k+1)) (time n k) = 1 / ((n:ℝ)+1) := by
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (time_mono n (Nat.lt_succ_self k)))]
  simp [time,add_div]

theorem overshoot (hf : f 0 = 0) (d R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : ℝ, 0 ≤ x → ∀ k, f ∈ first d x n k → time n k ≤ R →
      walk d f (time n k) < x+ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) R) (walk_cont d f).continuousOn
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hδ)] with n hn x hx k hk hr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (initial hf hx hk).ne'
  have hs := (time_mono n (Nat.lt_succ_self l)).le
  have hh := hc (time n (l+1)) ⟨time_nn n _,hr⟩ (time n l)
    ⟨time_nn n _,hs.trans hr⟩ (by rw [step_dist]; exact hn)
  rw [Real.dist_eq] at hh
  linarith [(lt_of_le_of_lt (le_abs_self _) hh),hk.2 l (Nat.lt_succ_self _)]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
