import DiskDet.BarrierScale

/-! # Covariance bounds for the change of scale -/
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

def sep (n k : ℕ) (z y : Boundary) := ‖1 - (V n z).val * conj (V k y).val‖

theorem sep_eq (n k : ℕ) (z y : Boundary) :
    sep n k z y = ‖(↑(R n * R k) : ℂ) * z.val - y.val‖ := by
  have hy : conj y.val * y.val = 1 := by
    rw [mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq,y.property]
    norm_num
  have hmul (b : ℂ) : ‖b‖ = ‖b * y.val‖ := by rw [norm_mul,y.property,mul_one]
  rw [sep,hmul,norm_sub_rev ((↑(R n * R k) : ℂ) * z.val)]
  unfold V
  rw [radialPoint_eq (Rpos n) (Rlt n),radialPoint_eq (Rpos k) (Rlt k),
    map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  congr 1
  linear_combination -(R n : ℂ) * (R k : ℂ) * z.val * hy

theorem sep_scale (n k : ℕ) (z y : Boundary) :
    1 - R n * R k ≤ sep n k z y := by
  have h := norm_sub_norm_le y.val ((↑(R n * R k) : ℂ) * z.val)
  rw [y.property,norm_mul,z.property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (Rpos _) (Rpos _)),norm_sub_rev] at h
  rw [sep_eq]
  exact h

theorem sep_pos (n k : ℕ) (z y : Boundary) : 0 < sep n k z y := by
  apply lt_of_lt_of_le _ (sep_scale n k z y)
  nlinarith [Rlt n,Rlt k,Rpos k]

theorem sep_triangle (n k : ℕ) (z y : Boundary) :
    |sep n k z y - ‖z.val - y.val‖| ≤ 1 - R n * R k := by
  rw [sep_eq]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_cancel_right,← sub_one_mul,norm_mul,z.property,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (by nlinarith [Rlt n,Rlt k,Rpos k])]
  linarith

theorem k_upper {n k : ℕ} {z y : Boundary} {t : ℝ}
    (h : Real.exp (-t) ≤ 2 * sep n k z y) :
    K (V n z) (V k y) ≤ 2 * t + 2 * Real.log 2 := by
  have he := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp,Real.log_mul (by norm_num) (sep_pos _ _ _ _).ne'] at he
  change -2 * Real.log (sep n k z y) ≤ _
  linarith

theorem k_scale (n k : ℕ) (z y : Boundary) :
    K (V n z) (V k y) ≤ 2 * scale k + 2 * Real.log 2 := by
  apply k_upper
  change delta k ≤ _
  nlinarith [Rspec k, Rlt n, Rpos k, sep_scale n k z y,sq_nonneg (1 - R k)]

theorem k_shell {n k : ℕ} {z y : Boundary}
    (h : delta (k+1) ≤ ‖z.val-y.val‖ ∨ n = k) :
    K (V n z) (V n y) ≤ 2 * scale k + 2 + 2 * Real.log 2 := by
  rcases h with h | rfl
  · have hu : K (V n z) (V n y) ≤ 2 * scale (k+1) + 2 * Real.log 2 := by
      apply k_upper
      change delta (k+1) ≤ _
      linarith [(abs_le.mp (sep_triangle n n z y)).1,sep_scale n n z y]
    unfold scale at *
    push_cast at hu
    linarith
  · linarith [k_scale n n z y]

theorem k_lower {n k : ℕ} (hkn : k ≤ n) {z y : Boundary} (h : ‖z.val-y.val‖ ≤ delta k) :
    2 * scale k - 2 * Real.log 3 ≤ K (V n z) (V k y) := by
  have h1 (i : ℕ) : 1 - R i ≤ delta i := by nlinarith [Rspec i,Rlt i,Rpos i]
  have hd : sep n k z y ≤ 3 * delta k := by
    nlinarith [(abs_le.mp (sep_triangle n k z y)).2,delta_anti hkn,
      h1 n,h1 k,mul_nonneg (sub_nonneg.mpr (Rlt n).le) (sub_nonneg.mpr (Rlt k).le)]
  have he := Real.log_le_log (sep_pos _ _ _ _) hd
  rw [Real.log_mul (by norm_num) (delta_pos _).ne',delta,Real.log_exp] at he
  change _ ≤ -2 * Real.log (sep n k z y)
  linarith

end Barrier

end Chart
end DiskDet.Sobolev

