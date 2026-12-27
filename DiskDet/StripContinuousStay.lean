import DiskDet.StripGridResample

/-! Continuous survival as a function of starting distance on the full real line. -/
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

def stay (x : ℝ) : Set Motion := {g | ∀ t : ℝ, 0 ≤ t → g t ≤ x}

theorem stay_closed (x : ℝ) : IsClosed (stay x) := by
  simp only [stay,setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_eval_const _) continuous_const

theorem stay_mono {y : ℝ} (h : x ≤ y) : stay x ⊆ stay y :=
  fun _ hg t ht => (hg t ht).trans h

theorem stay_sub (n : ℕ) (x : ℝ) : stay x ⊆ safe n x :=
  fun _ hg k => hg _ (time_nn n k)

theorem stay_compl (a x : ℝ) :
    process A a (stay x)ᶜ = freeSource.map (path A) (above (-drift a) x) := by
  rw [process,Measure.map_apply (plus_meas.comp (origin_meas A a)) (stay_closed x).measurableSet.compl,
    Measure.map_apply (path_meas A) (above_meas _ _)]
  congr 1
  ext ω
  rw [mem_preimage,mem_compl_iff,mem_preimage]
  change (¬ ∀ t : ℝ, 0 ≤ t → (plus ∘ origin A a) ω t ≤ x) ↔
    ∃ t : ℝ, 0 ≤ t ∧ x < walk _ (path A ω) t
  push Not
  exact exists_congr fun t => and_congr_right fun ht => by rw [process_eval A a ω ht]

theorem safe_neg (a : ℝ) (n : ℕ) (hx : x < 0) : process A a (safe n x) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (ae_map_iff (plus_meas.comp (origin_meas A a)).aemeasurable
    (safe_meas n x).compl).mpr
  filter_upwards [path_zero A] with ω hω h
  have he := h 0
  rw [process_eval A a ω (time_nn _ _)] at he
  simp only [time,walk,Nat.cast_zero,zero_div,hω,mul_zero,add_zero] at he
  exact hx.not_ge he

def remain (a x : ℝ) := (process A a (stay x)).toReal

theorem remain_eq (ha : a ∈ Ioo (0:ℝ) 2) (x : ℝ) :
    remain A a x = kernel (drift a) (max x 0) := by
  rcases le_or_gt 0 x with hx|hx
  · have h := stay_compl A a x
    rw [above_law A (drift_pos ha) hx,prob_compl_eq_one_sub (stay_closed x).measurableSet] at h
    have he := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,ENNReal.toReal_one,
      ENNReal.toReal_ofReal (exp_pos _).le] at he
    rw [remain,kernel,max_eq_left hx,← he,sub_sub_cancel]
  have hz := measure_mono_null (stay_sub 0 x) (safe_neg A a 0 hx)
  simp [remain,hz,max_eq_right hx.le,kernel]

theorem remain_cont (ha : a ∈ Ioo (0:ℝ) 2) : Continuous (remain A a) := by
  simp_rw [funext (remain_eq A ha)]
  unfold kernel
  fun_prop

theorem full_uniform (ha : a ∈ Ioo (0:ℝ) 2) :
    TendstoUniformly (remaining A a) (remain A a) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (remaining_uniform A ha) ε hε]
    with n hn x
  rw [remain_eq A ha]
  rcases le_or_gt 0 x with hx|hx
  · rw [max_eq_left hx]
    exact hn x hx
  simp [max_eq_right hx.le,kernel,remaining,safe_neg A a n hx,hε]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
