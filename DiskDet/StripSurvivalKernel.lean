import DiskDet.StripCrossingUniform

/-! The survival function for a future half-path started below the barrier. -/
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

def safe (n : ℕ) (x : ℝ) : Set Motion := {g | ∀ k : ℕ, g (time n k) ≤ x}

theorem safe_meas (n : ℕ) (x : ℝ) : MeasurableSet (safe n x) := by
  simp only [safe,setOf_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_eval_const _).measurable measurable_const

theorem safe_zero (n : ℕ) : safe n 0 = future n := by
  ext g
  constructor
  · intro h j hj
    have he : time n j.toNat = tick n j := by
      rw [time,tick,← Int.cast_natCast,Int.toNat_of_nonneg hj]
    rw [← he]
    exact h _
  intro h k
  have he : time n k = tick n k := by simp [tick,time]
  rw [he]
  exact h _ (by positivity)

theorem process_eval (a : ℝ) (ω : Ω) (ht : 0 ≤ t) :
    (plus ∘ origin A a) ω t = walk (-drift a) (path A ω) t := by
  simp only [Function.comp_apply,plus,origin,height,ContinuousMap.coe_mk,walk,abs_of_nonneg ht]
  ring

theorem safe_compl (a x : ℝ) (n : ℕ) :
    process A a (safe n x)ᶜ = chance A (drift a) x n := by
  rw [process,chance,Measure.map_apply (plus_meas.comp (origin_meas A a)) (safe_meas n x).compl,
    Measure.map_apply (path_meas A) (hit_meas _ _ _)]
  congr 1
  ext ω
  rw [mem_preimage,mem_compl_iff,mem_preimage]
  change (¬ ∀ k, (plus ∘ origin A a) ω (time n k) ≤ x) ↔ ∃ k, x < walk _ (path A ω) (time n k)
  simp only [not_forall,not_le,process_eval A a ω (time_nn n _)]

def remaining (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := (process A a (safe n x)).toReal

theorem remaining_eq (a : ℝ) (n : ℕ) (x : ℝ) :
    remaining A a n x = 1 - (chance A (drift a) x n).toReal := by
  have h := safe_compl A a x n
  rw [prob_compl_eq_one_sub (safe_meas n x)] at h
  rw [← h,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one,
    sub_sub_cancel]
  rfl

def kernel (d x : ℝ) := 1 - exp (-d*x)

theorem remaining_ge (ha : a ∈ Ioo (0:ℝ) 2) (n : ℕ) (x : ℝ) :
    kernel (drift a) x ≤ remaining A a n x := by
  rw [remaining_eq,kernel]
  exact sub_le_sub_left (chance_real_le A (drift_pos ha) _ _) _

theorem remaining_uniform (ha : a ∈ Ioo (0:ℝ) 2) :
    TendstoUniformlyOn (remaining A a) (kernel (drift a)) atTop (Ici (0:ℝ)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (uniform_chance A (drift_pos ha))) ε hε]
    with n hn x hx
  rw [remaining_eq,kernel,dist_sub_left]
  exact hn x hx

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
