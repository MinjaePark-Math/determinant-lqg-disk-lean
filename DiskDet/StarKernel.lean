import DiskDet.RadialBiasRecord
import Mathlib.MeasureTheory.Integral.Pi

/-! # Soft cubic distances for the positive perimeter moments -/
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

namespace Star

def root : Boundary := ⟨1,norm_one⟩
def dist3 (k : ℕ) (y z : Boundary) := max (delta k) ‖y.val^3-z.val^3‖
def A (k : ℕ) (y z : Boundary) := -Real.log (dist3 k y z)

theorem pos (k : ℕ) (y z : Boundary) : 0 < dist3 k y z :=
  (delta_pos k).trans_le (le_max_left _ _)

theorem cont_A (k : ℕ) : Continuous (Function.uncurry (A k)) := by
  change Continuous (fun p : Boundary × Boundary => -Real.log (dist3 k p.1 p.2))
  have h : Continuous (fun p : Boundary × Boundary => dist3 k p.1 p.2) :=
    continuous_const.max ((continuous_fst.subtype_val.pow 3).sub
      (continuous_snd.subtype_val.pow 3)).norm
  exact (h.log (fun p => (pos k p.1 p.2).ne')).neg

theorem cube_dist (y z : Boundary) : ‖y.val^3-z.val^3‖ ≤ 3 * ‖y.val-z.val‖ := by
  rw [show y.val^3-z.val^3 = (y.val^2+y.val*z.val+z.val^2)*(y.val-z.val) by ring,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_pow,norm_mul,norm_pow,y.property,z.property]
  norm_num

theorem covariance_bound (n : ℕ) (y z : Boundary) :
    K (V n y) (V n z) ≤ 2 * A n y z + 2 * Real.log 6 := by
  have hh := sep_scale n n y z
  have ht := (abs_le.mp (sep_triangle n n y z)).1
  have hd : dist3 n y z ≤ 6 * sep n n y z := by
    apply max_le
    · nlinarith [Rspec n,delta_pos n]
    · linarith [cube_dist y z]
  have he := Real.log_le_log (pos n y z) hd
  rw [Real.log_mul (by norm_num) (sep_pos _ _ _ _).ne'] at he
  change -2 * Real.log (sep n n y z) ≤ _
  unfold A
  linarith

theorem diag_diff (n : ℕ) {m : ℕ} (z : Fin m → Boundary) (i j : Fin m) :
    K (V n (z i)) (V n (z j)) ≤
      (if j = i then 2 * scale n else 0) +
      2 * (if j = i then 0 else A n (z i) (z j)) + 2 * Real.log 6 := by
  by_cases h : j = i
  · subst j
    simp only [diag,if_true,mul_zero,add_zero]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num)]
  · simpa only [if_neg h,zero_add] using covariance_bound n (z i) (z j)

end Star

end Barrier

end Chart
end DiskDet.Sobolev

