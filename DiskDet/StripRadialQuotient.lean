import DiskDet.StripGaussianBlock

/-! Real exponential tests of the gap above a killed Brownian trajectory. -/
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

def wave (b x : ℝ) := exp (b*x/2) - exp (-(b*x/2))

def ratio (d c b x : ℝ) := exp (-c*x^2) * wave b x / wave d x

def probe (d c b x y : ℝ) := ENNReal.ofReal (ratio d c b (x-y))

theorem wave_pos (hb : 0 < b) (hx : 0 < x) : 0 < wave b x :=
  sub_pos.mpr (exp_lt_exp.mpr (neg_lt_self (by positivity)))

theorem wave_mono (h : b ≤ d) (hx : 0 ≤ x) : wave b x ≤ wave d x := by
  have he : b*x/2 ≤ d*x/2 := by gcongr
  exact sub_le_sub (exp_le_exp.mpr he) (exp_le_exp.mpr (neg_le_neg he))

theorem wave_neg (b x : ℝ) : wave b (-x) = -wave b x := by
  simp only [wave,mul_neg,neg_div,neg_neg,neg_sub]

theorem ratio_nn (hd : 0 < d) (hb : 0 < b) (c : ℝ) (hx : 0 < x) : 0 ≤ ratio d c b x :=
  div_nonneg (mul_nonneg (exp_pos _).le (wave_pos hb hx).le) (wave_pos hd hx).le

theorem ratio_le (hd : 0 < d) (hc : 0 ≤ c) (hb : 0 < b) (h : b ≤ d) (hx : 0 < x) :
    ratio d c b x ≤ 1 := by
  rw [ratio,div_le_one (wave_pos hd hx)]
  refine (mul_le_of_le_one_left (wave_pos hb hx).le ?_).trans (wave_mono h hx.le)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg x))

theorem probe_meas (d c b x : ℝ) : Measurable (probe d c b x) := by
  unfold probe ratio wave
  fun_prop

def front (d t x : ℝ) := exp (-d*x/2 - d^2*t/4)

theorem wave_factor (d x t y : ℝ) :
    exp (-d*y/2 - d^2*t/4) * kernel d (x-y) = front d t x * wave d (x-y) := by
  rw [kernel,wave,front,mul_sub,mul_one,mul_sub (exp _) (exp _) (exp _),← exp_add,← exp_add,← exp_add]
  congr 2 <;> ring

theorem quad_diff (b c z : ℝ) :
    exp (quad c b z) - exp (quad c (-b) z) = exp (-c*z^2) * wave b z := by
  simp only [quad,wave,mul_sub,← exp_add,neg_mul,neg_div]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
