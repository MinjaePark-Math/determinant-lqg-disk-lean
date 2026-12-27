import DiskDet.StripGridWeight

/-! The event that the origin wins separates into independent past and future conditions. -/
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

def future (n : ℕ) : Set Motion := {g | ∀ j : ℤ, 0 ≤ j → g (tick n j) ≤ 0}
def past (n : ℕ) : Set Motion := {g | ∀ j : ℤ, j < 0 → g (tick n j) < 0}

theorem future_meas (n : ℕ) : MeasurableSet (future n) := by
  simp only [future,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_eval_const _).measurable measurable_const

theorem past_meas (n : ℕ) : MeasurableSet (past n) := by
  simp only [past,setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (continuous_eval_const _).measurable measurable_const

theorem sides_iff (n : ℕ) (g : Motion) :
    g ∈ record n ↔ plus g ∈ future n ∧ minus g ∈ past n := by
  have h₁ (j : ℤ) (h : 0 ≤ j) : plus g (tick n j) = g (tick n j) := by
    have h' : 0 ≤ tick n j := (tick_zero n).symm.trans_le ((tick_strict n).monotone h)
    exact congrArg g (abs_of_nonneg h')
  have h₂ (j : ℤ) (h : j < 0) : minus g (tick n j) = g (tick n j) := by
    have h' : tick n j ≤ 0 := ((tick_strict n).monotone h.le).trans_eq (tick_zero n)
    exact congrArg g (by rw [abs_of_nonpos h',neg_neg] : -|tick n j| = tick n j)
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun j hj => (h₁ j hj).trans_le (h j),fun j hj => (h₂ j hj).trans_lt (k j hj)⟩
  rintro ⟨h,k⟩
  have he (j) (hj : j < 0) := (h₂ j hj).symm.trans_lt (k j hj)
  exact ⟨fun j => (lt_or_ge j 0).elim (fun hj => (he j hj).le)
    (fun hj => (h₁ j hj).symm.trans_le (h j hj)),he⟩

theorem origin_halves (a : ℝ) :
    IndepFun (plus ∘ origin A a) (minus ∘ origin A a) freeSource := by
  have hf : plus ∘ origin A a = sink a ∘ forward A := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,plus,origin,height,sink,level,forward,
      ContinuousMap.coe_mk,abs_abs]
  have hg : minus ∘ origin A a = sink a ∘ backward A := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,minus,origin,height,sink,level,backward,
      ContinuousMap.coe_mk,abs_neg,abs_abs]
  rw [hf,hg]
  exact (independent_halves A).comp (sink_meas a) (sink_meas a)

end Contest
end DiskDet.DiameterGreen.Grid
