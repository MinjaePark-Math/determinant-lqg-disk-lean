import DiskDet.StripCutTest

/-! An exact grid identity between the original continuation and a new independent continuation. -/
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

theorem hist_eval (ht : 0 ≤ t) (f : Motion) : history t f t = f t := by
  simp [history,abs_of_nonneg ht]

def pair (t : ℝ) (H G : Motion → ℝ≥0∞) (f : Motion) := H (history t f) * G (restart t f)

theorem pay_eq (ha : a ∈ Ioo (0:ℝ) 2) (n k : ℕ) (hh : Measurable H) (hg : Measurable G) :
    let t := time n k
    (∫⁻ g, pay A a n t (pair t H G) 1 g ∂(conditioned A ha n).toMeasure) =
      ∫⁻ g, pay A a n t (H ∘ history t) G g ∂(conditioned A ha n).toMeasure := by
  intro t
  have ht : 0 ≤ t := time_nn n k
  let F := fun z : Motion × Motion => H z.1 * G z.2
  have hf : Measurable F := (hh.comp measurable_fst).mul (hg.comp measurable_snd)
  refine Eq.trans ?_ ((resample A ha n k hf).trans ?_)
  · apply lintegral_congr
    intro g
    change pay A a n t (pair t H G) 1 g = guard A a n t (history t g) * pair t H G g
    simp only [pay,guard,hist_eval ht,Pi.one_apply,setLIntegral_one,mul_comm]
  apply lintegral_congr
  intro g
  change (∫⁻ f in safe n (-(history t g t)), H (history t g) * G f ∂process A a) =
    pay A a n t (H ∘ history t) G g
  rw [hist_eval ht,lintegral_const_mul _ hg]
  rfl

theorem history_cont (t : ℝ) : Continuous (history t) :=
  ContinuousMap.continuous_precomp ⟨_,continuous_abs.min (continuous_const (y := t))⟩

theorem restart_cont (t : ℝ) : Continuous (restart t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.eval (continuous_snd.abs.add continuous_const)).sub
    (continuous_fst.eval continuous_const)

theorem pair_meas (t : ℝ) (hh : Measurable H) (hg : Measurable G) :
    Measurable (pair t H G) := (hh.comp (history_meas t)).mul (hg.comp (restart_meas t))

theorem pair_cont (t : ℝ) (hh : Continuous (fun f => (H f).toReal))
    (hg : Continuous (fun f => (G f).toReal)) :
    Continuous (fun f => (pair t H G f).toReal) := by
  simp only [pair,ENNReal.toReal_mul]
  exact (hh.comp (history_cont t)).mul (hg.comp (restart_cont t))

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
