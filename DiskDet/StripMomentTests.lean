import DiskDet.StripEntranceLaw

/-! Products of Laplace tests at earlier times and a terminal radial transform. -/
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

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

def earlier (S : Finset ℝ) (p : ℝ → ℝ) (f : Motion) :=
  ∏ s ∈ S, weight (p s) 0 (f s)

theorem earlier_meas (S : Finset ℝ) (p : ℝ → ℝ) : Measurable (earlier S p) :=
  Finset.measurable_prod _ fun s _ => (weight_meas _ _).comp (continuous_eval_const s).measurable

def Past (S : Finset ℝ) (t : ℝ) := ∀ s ∈ S, 0 < s ∧ s < t

theorem earlier_hist (hs : Past S t) (p : ℝ → ℝ) (f : Motion) :
    earlier S p (history t f) = earlier S p f := by
  unfold earlier
  apply Finset.prod_congr rfl
  intro s h
  have hv := hs s h
  simp [history,abs_of_pos hv.1,min_eq_left hv.2.le]

theorem weight_add (c b v x : ℝ) :
    weight v 0 x * weight c b x = weight (v+c) b x := by
  unfold weight quad
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem obs_add (d c b v x : ℝ) :
    weight v 0 x * observable d c b (-x) = observable d (v+c) b (-x) := by
  unfold weight quad observable normalized ratio
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  rw [neg_sq,show -(v+c)*x^2 = -v*x^2+c*(-x^2) by ring,
    zero_mul,zero_div,add_zero,exp_add,show c * -x^2 = -c*x^2 by ring]
  ring

def left (ha : a ∈ Ioo (0:ℝ) 2) (S : Finset ℝ) (p : ℝ → ℝ) (c b t : ℝ) :=
  ∫⁻ f, earlier S p f * observable (drift a) c b (-f t) ∂(rightLaw A ha).toMeasure

def scalar (S : Finset ℝ) (p : ℝ → ℝ) (c b t : ℝ) :=
  ∫⁻ f, earlier S p f * weight c b (f t) ∂process A 2

def right (S : Finset ℝ) (p : ℝ → ℝ) (d c b t : ℝ) :=
  ENNReal.ofReal (exp (-d^2*t/4)) *
    (scalar A S p c b t * (scalar A S p c 0 t)^2)

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
