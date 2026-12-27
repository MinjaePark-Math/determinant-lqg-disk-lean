import DiskDet.StripSurvivalRate

/-! Change the Gaussian drift up to a deterministic cut, allowing first passage tests. -/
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

def time (n k : ℕ) : ℝ := (k:ℝ) / ((n:ℝ)+1)

theorem time_mono (n : ℕ) : StrictMono (time n) := fun _ _ h =>
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem time_nn (n k : ℕ) : 0 ≤ time n k := by unfold time; positivity

def walk (d : ℝ) (f : Motion) (t : ℝ) := f t + d*t

theorem walk_meas (d t : ℝ) : Measurable (fun f => walk d f t) :=
  (continuous_eval_const _).measurable.add measurable_const

def first (d x : ℝ) (n k : ℕ) : Set Motion :=
  {f | x < walk d f (time n k) ∧ ∀ l < k, walk d f (time n l) ≤ x}

theorem first_meas (d x : ℝ) (n k : ℕ) : MeasurableSet (first d x n k) := by
  simp only [first,setOf_and,setOf_forall]
  exact (measurableSet_lt measurable_const (walk_meas _ _)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (walk_meas _ _) measurable_const)

theorem first_unique (hk : f ∈ first d x n k) (hl : f ∈ first d x n l) : k = l :=
  le_antisymm (le_of_not_gt fun h => hl.1.not_ge (hk.2 _ h))
    (le_of_not_gt fun h => hk.1.not_ge (hl.2 _ h))

theorem shifted_first (d x : ℝ) (n k : ℕ) (ω : Ω) :
    moved A 0 (time n k) d ω ∈ first d x n k ↔ path A ω ∈ first (-d) x n k := by
  have he (l : ℕ) (hl : l ≤ k) :
      walk d (moved A 0 (time n k) d ω) (time n l) = walk (-d) (path A ω) (time n l) := by
    simp only [walk,moved,ramp,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.coe_mk,abs_zero,abs_of_nonneg (time_nn n k),sub_zero,
      abs_of_nonneg (time_nn n l),abs_of_nonpos (sub_nonpos.mpr ((time_mono n).monotone hl))]
    ring
  simp only [first,mem_setOf_eq,he k le_rfl]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by rw [he l hl.le]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
