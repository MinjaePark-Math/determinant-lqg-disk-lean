import DiskDet.StripOvershoot

/-! Almost sure convergence of the crossing weight, also for a varying barrier. -/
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

theorem high (hd : 0 < d) (R : ℝ) :
    ∀ᵐ ω ∂freeSource, ∃ m : ℕ, R < walk d (path A ω) m := by
  filter_upwards [sublinear A (half_pos hd)] with ω h
  obtain ⟨N,hN⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N:ℝ) (R/(d/2)))
  have hb := (div_lt_iff₀ (half_pos hd)).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  have hz : (N:ℝ) < |(m:ℝ)| :=
    (lt_of_le_of_lt (le_max_left _ _) hm).trans_le (le_abs_self _)
  have hu := hN m hz
  rw [abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity)] at hu
  refine ⟨m,?_⟩
  unfold walk
  linarith [neg_le_abs (path A ω m)]

theorem fee_along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto u atTop (𝓝 x)) (hf : f 0 = 0) (m : ℕ) (hh : x < walk d f m) :
    Tendsto (fun n => cost d (u n) (φ n) f) atTop (𝓝 (ENNReal.ofReal (exp (-d*x)))) := by
  classical
  let y := fun n => if h : ∃ k, f ∈ first d (u n) (φ n) k then
    walk d f (time (φ n) h.choose) else u n
  have he : ∀ᶠ n in atTop, u n < walk d f m := ht.eventually (gt_mem_nhds hh)
  have hz : Tendsto (fun n => y n - u n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he,hφ.eventually (overshoot hf d m hε)] with n hn hk
    have hi := first_exists m hn (φ n)
    have hj := hi.choose_spec
    have hr := hk _ (hu n) _ hj (early m hn hj)
    simp only [y,dif_pos hi,Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hj.1)]
    linarith
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa only [sub_add_cancel,zero_add] using hz.add ht
  refine (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp (hy.const_mul (-d)))).congr' ?_
  filter_upwards [he] with n hn
  have hi := first_exists m hn (φ n)
  simp only [Function.comp_apply,dif_pos hi,cost_at hi.choose_spec]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
