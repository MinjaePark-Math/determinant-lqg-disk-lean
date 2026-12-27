import DiskDet.StripCrossingCost

/-! The probability of ever crossing a barrier on an infinite grid. -/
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

def hit (d x : ℝ) (n : ℕ) : Set Motion := {f | ∃ k, x < walk d f (time n k)}

theorem hit_union (d x : ℝ) (n : ℕ) : hit d x n = ⋃ k, first d x n k := by
  ext g
  rw [mem_iUnion]
  constructor
  · intro h
    change ∃ k, x < walk d g (time n k) at h
    exact ⟨Nat.find h,Nat.find_spec h,fun l hl => le_of_not_gt (Nat.find_min h hl)⟩
  rintro ⟨k,hk⟩
  exact ⟨k,hk.1⟩

theorem hit_meas (d x : ℝ) (n : ℕ) : MeasurableSet (hit d x n) := by
  rw [hit_union]
  exact MeasurableSet.iUnion (first_meas _ _ _)

def cost (d x : ℝ) (n : ℕ) (f : Motion) := ∑' k, fee d x n k f

theorem cost_meas (d x : ℝ) (n : ℕ) : Measurable (cost d x n) :=
  Measurable.ennreal_tsum (fee_meas _ _ _)

theorem cost_at (hk : f ∈ first d x n k) :
    cost d x n f = ENNReal.ofReal (exp (-d * walk d f (time n k))) := by
  rw [cost,tsum_eq_single k,fee,Set.indicator_of_mem hk]
  exact fun l hl => Set.indicator_of_notMem (fun h => hl (first_unique h hk)) _

theorem cost_le (hd : 0 < d) (x : ℝ) (n : ℕ) (f : Motion) :
    cost d x n f ≤ ENNReal.ofReal (exp (-d * x)) := by
  by_cases h : ∃ k, f ∈ first d x n k
  · obtain ⟨k,hk⟩ := h
    rw [cost_at hk]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk.1.le
      (neg_nonpos.mpr hd.le)))
  have hz (k) : fee d x n k f = 0 := Set.indicator_of_notMem (fun hk => h ⟨k,hk⟩) _
  simp [cost,hz]

theorem hit_cost (d x : ℝ) (n : ℕ) :
    freeSource.map (path A) (hit (-d) x n) =
      ∫⁻ ω, cost d x n (path A ω) ∂freeSource := by
  have h : Pairwise (Function.onFun Disjoint (first (-d) x n)) :=
    fun _ _ hne => Set.disjoint_left.mpr (fun _ hk hl => hne (first_unique hk hl))
  rw [hit_union,measure_iUnion h (first_meas _ _ _)]
  simp_rw [first_cost]
  exact (lintegral_tsum (fun k => ((fee_meas d x n k).comp (path_meas A)).aemeasurable)).symm

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
