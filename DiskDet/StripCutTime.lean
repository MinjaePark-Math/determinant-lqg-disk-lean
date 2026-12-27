import DiskDet.StripRationalCut

/-! Continuity of the two path tests when the time of the cut moves. -/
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

variable {G H : Motion → ℝ≥0∞}

theorem history_time (f : Motion) : Continuous (fun t => history t f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.abs.min continuous_fst)

theorem restart_time (f : Motion) : Continuous (fun t => restart t f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (f.continuous.comp (continuous_snd.abs.add continuous_fst)).sub
    (f.continuous.comp continuous_fst)

theorem pair_time (hh : Continuous (fun f => (H f).toReal))
    (hg : Continuous (fun f => (G f).toReal)) (f : Motion) :
    Continuous (fun t => (pair t H G f).toReal) := by
  simp only [pair,ENNReal.toReal_mul]
  exact (hh.comp (history_time f)).mul (hg.comp (restart_time f))

def value (ha : a ∈ Ioo (0:ℝ) 2) (U : ℝ → Motion → ℝ≥0∞) (G : Motion → ℝ≥0∞) (t : ℝ) :=
  ∫ f, settled A a t (U t) G f ∂(rightLaw A ha).toMeasure

theorem value_cont (ha : a ∈ Ioo (0:ℝ) 2) {U : ℝ → Motion → ℝ≥0∞}
    (hu : ∀ t, Continuous (fun f => (U t f).toReal))
    (hv : ∀ f, Continuous (fun t => (U t f).toReal))
    (hb : ∀ t f, U t f ≤ 1) (hg : ∀ f, G f ≤ 1) :
    Continuous (value A ha U G) := by
  unfold value
  have hc := reward_cont A ha hg
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro t
    exact ((hu t).mul (hc.comp (continuous_eval_const t).neg)).aestronglyMeasurable
  · exact fun t => Eventually.of_forall (settled_norm A a t (hb t) hg)
  exact Eventually.of_forall fun f => (hv f).mul (hc.comp f.continuous.neg)

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
