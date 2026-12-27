import DiskDet.StripWeightedStay

/-! Passing to a weak limit with uniformly varying bounded nonnegative tests. -/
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

open scoped BoundedContinuousFunction

theorem below (hg : ∀ f, G f ≤ 1) (g : Motion) : (G g).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hg g)

theorem unit_norm (hg : ∀ f, G f ≤ 1) (g : Motion) : ‖(G g).toReal‖ ≤ 1 := by
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact below hg g

theorem weak_uniform {P : ℕ → ProbabilityMeasure Motion} {Q : ProbabilityMeasure Motion}
    (hP : Tendsto P atTop (𝓝 Q)) {F : ℕ → Motion → ℝ≥0∞}
    (hm : ∀ n, Measurable (F n)) (hf : ∀ n g, F n g ≤ 1)
    {L : Motion → ℝ} (hc : Continuous L) (hb : ∀ g, ‖L g‖ ≤ 1)
    (hu : TendstoUniformly (fun n g => (F n g).toReal) L atTop) :
    Tendsto (fun n => (∫⁻ g, F n g ∂(P n).toMeasure).toReal) atTop
      (𝓝 (∫ g, L g ∂Q.toMeasure)) := by
  let M : Motion →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨L,hc⟩ 2 (by
    intro x y
    exact (dist_le_norm_add_norm _ _).trans (by change ‖L x‖ + ‖L y‖ ≤ 2; linarith [hb x,hb y]))
  have h₀ : Tendsto (fun n => ∫ g, L g ∂(P n).toMeasure) atTop (𝓝 (∫ g, L g ∂Q.toMeasure)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP M
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h₀ (ε/2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)] with n hn hh
  refine lt_of_le_of_lt (dist_triangle _ (∫ g, L g ∂(P n).toMeasure) _)
    (add_lt_add_of_le_of_lt ?_ hn |>.trans_eq (add_halves ε))
  have hi := Integrable.of_bound (μ := (P n).toMeasure)
    (hm n).ennreal_toReal.aestronglyMeasurable 1 (Eventually.of_forall (unit_norm (hf n)))
  have hj : Integrable L (P n).toMeasure := M.integrable _
  rw [← integral_toReal (hm n).aemeasurable (Eventually.of_forall fun g =>
    (hf n g).trans_lt ENNReal.one_lt_top),dist_eq_norm,← integral_sub hi hj]
  have hv : ∀ᵐ g ∂(P n).toMeasure, ‖(F n g).toReal - L g‖ ≤ ε/2 :=
    Eventually.of_forall fun g => by rw [← dist_eq_norm,dist_comm]; exact (hh g).le
  simpa using norm_integral_le_of_norm_le_const hv

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
