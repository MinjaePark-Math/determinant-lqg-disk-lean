import DiskDet.StripMeshSteps

/-! Continuous limits of the radial grid samples on a common conull set. -/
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

variable {A} {x : FreeSample} {m n : ℕ} {t s : ℝ}

theorem GoodPath.after (h : GoodPath A x) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ j ≥ n, Fine A x m j := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h m)
  exact (eventually_ge_atTop N).mono (fun _ hn j hj => hN j (hn.trans hj))

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem chain (h : ∀ j ≥ n, Fine A x m j) (ht : |t| ≤ m) {k : ℕ} (hk : n ≤ k) :
    dist (sample A x k t) (sample A x n t) ≤ step n - step k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    refine (dist_triangle _ (sample A x k t) _).trans (le_trans
      (add_le_add ((h (k+1) (by omega)).jump ht) ih) ?_)
    rw [step,step,step,pow_succ]
    linarith

def limit (A : SmoothBasis) (x : FreeSample) (t : ℝ) :=
  limUnder atTop (fun n => sample A x n t)

theorem GoodPath.tends (h : GoodPath A x) (t : ℝ) :
    Tendsto (fun n => sample A x n t) atTop (𝓝 (limit A x t)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt |t|
  have hc : CauchySeq (fun n => sample A x n t) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨n,hn,hs⟩ := ((h.after m).and
      (step_zero.eventually_lt_const he)).exists
    refine ⟨n,fun k hk => (chain hn hm.le hk).trans_lt ?_⟩
    exact (sub_le_self _ (show 0 ≤ step k by unfold step; positivity)).trans_lt hs
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  rw [limit,hy.limUnder_eq]
  exact hy

theorem GoodPath.error (h : GoodPath A x) (hn : ∀ j ≥ n, Fine A x m j) (ht : |t| ≤ m) :
    dist (limit A x t) (sample A x n t) ≤ step n := by
  refine le_of_tendsto ((h.tends t).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (chain hn ht hk).trans (sub_le_self _ (by unfold step; positivity))

theorem GoodPath.cont (h : GoodPath A x) : Continuous (limit A x) := by
  apply Metric.continuous_iff.mpr
  intro t ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (|t|+1)
  obtain ⟨n,hn,hs⟩ := ((h.after m).and
    (step_zero.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  refine ⟨min 1 (1/16^n),by positivity,?_⟩
  intro s hd
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  have hu : |s| ≤ m := by
    rw [Real.dist_eq] at hd₁
    linarith [abs_sub_abs_le_abs_sub s t]
  have ht : |t| ≤ m := by linarith
  have hx := (hn n le_rfl).close hu ht hd₂
  have hy := h.error hn ht
  rw [dist_comm] at hy
  exact (dist_triangle _ (sample A x n s) _).trans_lt
    ((add_le_add (h.error hn hu) ((dist_triangle _ (sample A x n t) _).trans
      (add_le_add hx hy))).trans_lt (by linarith))

end Grid
end DiskDet.DiameterGreen
