import DiskDet.RealRadius

/-! # Covariance shells with unequal real cutoff widths -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace Arbitrary

def sep (n k : Radius) (z y : Boundary) := ‖1 - (pt n z).val * conj (pt k y).val‖

theorem sep_eq (n k : Radius) (z y : Boundary) :
    sep n k z y = ‖(↑(n.val * k.val) : ℂ) * z.val - y.val‖ := by
  have hy : conj y.val * y.val = 1 := by
    rw [mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq,y.property]
    norm_num
  have hmul (b : ℂ) : ‖b‖ = ‖b * y.val‖ := by rw [norm_mul,y.property,mul_one]
  rw [sep,hmul,norm_sub_rev ((↑(n.val * k.val) : ℂ) * z.val)]
  unfold pt
  rw [radialPoint_eq (n.property.1) (n.property.2),radialPoint_eq (k.property.1) (k.property.2),
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  congr 1
  linear_combination -(n.val : ℂ) * (k.val : ℂ) * z.val * hy

theorem sep_scale (n k : Radius) (z y : Boundary) :
    1 - n.val * k.val ≤ sep n k z y := by
  have h := norm_sub_norm_le y.val ((↑(n.val * k.val) : ℂ) * z.val)
  rw [y.property,norm_mul,z.property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (n.property.1) (k.property.1)),norm_sub_rev] at h
  rw [sep_eq]
  exact h

theorem sep_pos (n k : Radius) (z y : Boundary) : 0 < sep n k z y := by
  apply lt_of_lt_of_le _ (sep_scale n k z y)
  nlinarith [n.property.2,k.property.2,k.property.1]

theorem sep_triangle (n k : Radius) (z y : Boundary) :
    |sep n k z y - ‖z.val - y.val‖| ≤ 1 - n.val * k.val := by
  rw [sep_eq]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_right,← sub_one_mul,norm_mul,z.property,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (by nlinarith [n.property.2,k.property.2,k.property.1])]
  linarith

theorem k_upper {n k : Radius} {z y : Boundary} {t : ℝ}
    (h : Real.exp (-t) ≤ 2 * sep n k z y) :
    K (pt n z) (pt k y) ≤ 2 * t + 2 * Real.log 2 := by
  have he := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,Real.log_mul (by norm_num) (sep_pos _ _ _ _).ne'] at he
  change -2 * Real.log (sep n k z y) ≤ _
  linarith


theorem width_le (r t : Radius) (z y : Boundary) :
    width r ≤ 2 * sep r t z y ∧ width t ≤ 2 * sep r t z y := by
  unfold width
  have h := sep_scale r t z y
  constructor
  · nlinarith [r.property.1,t.property.2,sq_nonneg (1-r.val)]
  · nlinarith [r.property.2,t.property.1,sq_nonneg (1-t.val)]

theorem k_scale (n : Radius) (k : ℕ) (z y : Boundary) :
    K (pt n z) (V k y) ≤ 2 * scale k + 2 * Real.log 2 := by
  change K (pt n z) (pt (tick k) y) ≤ _
  apply k_upper
  have he : width (tick k) = delta k := Rspec k
  exact he.symm.le.trans (width_le n (tick k) z y).2

theorem k_distance {z y : Boundary} (h : z ≠ y) (n k : Radius) :
    K (pt n z) (pt k y) ≤ kernelBound z y := by
  have hp : 0 < ‖z.val-y.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  have ht := k_upper (n := n) (k := k) (z := z) (y := y)
    (t := -Real.log ‖z.val-y.val‖) (by
      rw [neg_neg,Real.exp_log hp]
      linarith [(abs_le.mp (sep_triangle n k z y)).1,sep_scale n k z y])
  unfold kernelBound
  linarith

theorem k_lower {r : Radius} {k : ℕ} (hr : width r ≤ delta k)
    {z y : Boundary} (h : ‖z.val-y.val‖ ≤ delta k) :
    2 * scale k - 2 * Real.log 3 ≤ K (pt r z) (V k y) := by
  have h1 (t : Radius) : 1 - t.val ≤ width t := by
    unfold width
    nlinarith [t.property.1,t.property.2]
  let t := tick k
  have hw : width t = delta k := Rspec k
  have hd : sep r t z y ≤ 3 * delta k := by
    nlinarith [(abs_le.mp (sep_triangle r t z y)).2,h1 r,h1 t,
      mul_nonneg (sub_nonneg.mpr r.property.2.le) (sub_nonneg.mpr t.property.2.le)]
  have he := Real.log_le_log (sep_pos _ _ _ _) hd
  rw [Real.log_mul (by norm_num) (delta_pos _).ne',delta,Real.log_exp] at he
  change _ ≤ -2 * Real.log (sep r t z y)
  linarith

theorem find_shell {r t : Radius} {l : ℕ} (hr : width r ≤ delta l)
    (ht : width t ≤ delta l) {z y : Boundary} (hd : ‖z.val - y.val‖ ≤ delta l) :
    ∃ k ≥ l, width r ≤ delta k ∧ width t ≤ delta k ∧ ‖z.val-y.val‖ ≤ delta k ∧
      K (pt r z) (pt t y) ≤ 2 * scale k + 2 + 2 * Real.log 2 := by
  classical
  let P := fun i => width r ≤ delta i ∧ width t ≤ delta i ∧ ‖z.val-y.val‖ ≤ delta i
  have h0 : P l := ⟨hr,ht,hd⟩
  have hn : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  have hδ : Tendsto delta atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hn
  obtain ⟨N,hN,hNl⟩ := ((hδ.eventually (gt_mem_nhds (width_pos r))).and
    (eventually_ge_atTop l)).exists
  let k := Nat.findGreatest P N
  have hk : P k := Nat.findGreatest_spec (P := P) hNl h0
  have hkn : k < N := lt_of_le_of_ne (Nat.findGreatest_le _) (by
    intro he
    have h1 := hk.1
    rw [he] at h1
    exact hN.not_ge h1)
  refine ⟨k,Nat.le_findGreatest hNl h0,hk.1,hk.2.1,hk.2.2,?_⟩
  have hu : delta (k+1) ≤ 2 * sep r t z y := by
    by_contra! h
    apply Nat.findGreatest_is_greatest (P := P) (show k < k+1 by omega)
      (show k+1 ≤ N by omega)
    exact ⟨(width_le r t z y).1.trans h.le,(width_le r t z y).2.trans h.le,
      by linarith [(abs_le.mp (sep_triangle r t z y)).1,sep_scale r t z y]⟩
  have ha : K (pt r z) (pt t y) ≤ 2 * scale (k+1) + 2 * Real.log 2 := k_upper hu
  unfold scale at ha ⊢
  push_cast at ha
  linarith

end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

