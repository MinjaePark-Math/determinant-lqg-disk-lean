import DiskDet.BarrierTruncation

/-! # Summable losses and close-pair bounds for every subcritical parameter -/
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

def pairTerm (a b : ℝ) (k : ℕ) := pairBound a b k * ENNReal.ofReal (2 * delta k)
def pairTail (a b : ℝ) (l : ℕ) := ∑' j, pairTerm a b (j+l)
def lossTail (a b : ℝ) (l : ℕ) := ∑' j, lossBound a b (j+l)

theorem choose_barrier {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ b : ℝ, a < b ∧ rate a b < 1 := by
  have h : 0 < 1 - a^2/4 := by nlinarith
  refine ⟨a + (1 - a^2/4),by linarith,?_⟩
  unfold rate
  nlinarith [mul_pos (sub_pos.mpr ha') h]

theorem series {t : ℝ} (ht : 0 < t) (C : ℝ) :
    (∑' k, ENNReal.ofReal (Real.exp (C - t * scale k))) ≠ ⊤ := by
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).mul_left (Real.exp (C-t))
  have he (k : ℕ) : Real.exp (C - t * scale k) = Real.exp (C-t) * Real.exp (-t)^k := by
    rw [← Real.exp_nat_mul,← Real.exp_add,scale]
    congr 1
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem loss_zero {a b : ℝ} (h : a < b) : Tendsto (lossTail a b) atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add
  exact series (t := ((b-a)/2)^2) (by have := sub_pos.mpr h; positivity) _

theorem pair_zero {a b : ℝ} (h : rate a b < 1) : Tendsto (pairTail a b) atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add
  let C := a^2/4 * (2+2*Real.log 2+4*Real.log 3)
  have he : pairTerm a b = fun k =>
      ENNReal.ofReal (Real.exp ((C + Real.log 2) - (1-rate a b) * scale k)) := by
    funext k
    unfold pairTerm pairBound delta C
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_log (show (0:ℝ)<2 by norm_num)]
    simp only [Real.log_exp]
    rw [← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact series (sub_pos.mpr h) _

theorem slice {T : Type} [MeasurableSpace T] {f : (ℕ → ℝ) → Boundary → T}
    (hf : Measurable (Function.uncurry f)) (z : Boundary) :
    Measurable (fun x => f x z) := by
  change Measurable (Function.uncurry f ∘ (fun x => (x,z)))
  exact hf.comp (measurable_id.prodMk measurable_const)

theorem loss_meas (a b : ℝ) (n k : ℕ) (z : Boundary) :
    Measurable (fun x => loss a b n k x z) := by
  have hx (i) : Measurable (fun x => X i x z) :=
    slice (Xmeas i) z
  unfold loss
  fun_prop

theorem G_mean {a b : ℝ} (ha : 0 < a) (hab : a < b) (l n : ℕ) (z : Boundary) :
    1 ≤ (∫⁻ x, G a b l n x z ∂Pstd) + lossTail a b l := by
  rw [← Wmean a n z]
  apply le_trans (lintegral_mono (μ := Pstd) (fun x => G_loss hab l n x z))
  have hm : Measurable (fun x => G a b l n x z) :=
    slice (Gmeas a b l n) z
  rw [lintegral_add_left hm,lintegral_tsum (fun j => (loss_meas a b n (j+l) z).aemeasurable)]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum fun j => loss_integral ha hab n (j+l) z)

end Barrier

end Chart
end DiskDet.Sobolev

