import DiskDet.FourierProduct
import DiskDet.CircleBase

/-! # Integer radial scales and Gaussian kernel notation -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

def scale (n : ℕ) : ℝ := n + 1
def delta (n : ℕ) := Real.exp (-scale n)
def R (n : ℕ) := Real.sqrt (1 - delta n)
def V (n : ℕ) (z : Boundary) := radialPoint (R n) z
def X (n : ℕ) := fourier (R n)
def W (a : ℝ) (n : ℕ) := density a (R n)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem delta_pos (n : ℕ) : 0 < delta n := Real.exp_pos _
theorem delta_lt (n : ℕ) : delta n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (scale_pos _))
theorem Rpos (n : ℕ) : 0 < R n := Real.sqrt_pos.mpr (sub_pos.mpr (delta_lt n))
theorem Rspec (n : ℕ) : 1 - R n ^ 2 = delta n := by
  rw [R, Real.sq_sqrt (sub_nonneg.mpr (delta_lt n).le)]
  ring
theorem Rlt (n : ℕ) : R n < 1 := by nlinarith [Rspec n,delta_pos n]
theorem Rtime (n : ℕ) : timeAt (R n) = scale n := by
  rw [timeAt,Rspec,delta,Real.log_exp,neg_neg]
theorem diag (n : ℕ) (z : Boundary) : K (V n z) (V n z) = 2 * scale n :=
  radial_variance (Rpos n) (Rlt n) (Rspec n) z
theorem delta_anti : Antitone delta := by
  intro i j hij
  unfold delta scale
  exact Real.exp_le_exp.mpr (neg_le_neg (add_le_add_right (Nat.cast_le.mpr hij) _))
theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => by unfold scale; linarith)
    tendsto_natCast_atTop_atTop

theorem Xmeas (n : ℕ) : Measurable (Function.uncurry (X n)) :=
  measurable_fourier (Rpos n) (Rlt n)
theorem Wmeas (a : ℝ) (n : ℕ) : Measurable (Function.uncurry (W a n)) :=
  measurable_density a (Rpos n) (Rlt n)
theorem Wpos (a : ℝ) (n : ℕ) (x : ℕ → ℝ) (z : Boundary) : 0 < W a n x z := Real.exp_pos _
theorem Wmean (a : ℝ) (n : ℕ) (z : Boundary) :
    (∫⁻ x, ENNReal.ofReal (W a n x z) ∂Pstd) = 1 :=
  mean_density a (Rpos n) (Rlt n) z
theorem Weq (a : ℝ) (n : ℕ) (x : ℕ → ℝ) (z : Boundary) :
    W a n x z = Real.exp (a / 2 * X n x z - a^2 * scale n / 4) := by
  rw [W,density,weight,Rtime,X]

end Barrier

end Chart
end DiskDet.Sobolev

