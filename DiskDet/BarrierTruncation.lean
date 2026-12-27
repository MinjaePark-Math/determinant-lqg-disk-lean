import DiskDet.BarrierMoments
import DiskDet.BarrierKernel

/-! # First and second moments under a linear upper barrier -/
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

open scoped Classical

def keep (b : ℝ) (l : ℕ) (x : ℕ → ℝ) (z : Boundary) : Prop :=
  ∀ k ≥ l, X k x z ≤ b * scale k

def G (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (z : Boundary) : ℝ≥0∞ :=
  if keep b l x z then ENNReal.ofReal (W a n x z) else 0

theorem Gmeas (a b : ℝ) (l n : ℕ) : Measurable (Function.uncurry (G a b l n)) := by
  have hk : MeasurableSet {p : (ℕ → ℝ) × Boundary | keep b l p.1 p.2} := by
    simp only [keep,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (Xmeas k) measurable_const
  exact Measurable.ite hk (Wmeas a n).ennreal_ofReal measurable_const

theorem G_le (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (z : Boundary) :
    G a b l n x z ≤ ENNReal.ofReal (W a n x z) := by
  unfold G
  split <;> simp

def loss (a b : ℝ) (n k : ℕ) (x : ℕ → ℝ) (z : Boundary) :=
  ENNReal.ofReal (Real.exp (a/2 * X n x z + 0 * X n x z + (b-a)/2 * X k x z +
    (-a^2*scale n/4 - (b-a)/2 * b * scale k)))

def lossBound (a b : ℝ) (k : ℕ) :=
  ENNReal.ofReal (Real.exp (a * ((b-a)/2) * Real.log 2 - ((b-a)/2)^2 * scale k))

theorem loss_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (n k : ℕ) (z : Boundary) :
    (∫⁻ x, loss a b n k x z ∂Pstd) ≤ lossBound a b k := by
  unfold loss lossBound
  rw [exp_three]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (k_scale n k z z)
    (show 0 ≤ a/2 * ((b-a)/2) by have := sub_pos.mpr hab; positivity)
  linarith only [h]

theorem G_loss {a b : ℝ} (hab : a < b) (l n : ℕ) (x : ℕ → ℝ) (z : Boundary) :
    ENNReal.ofReal (W a n x z) ≤ G a b l n x z + ∑' j, loss a b n (j+l) x z := by
  unfold G
  split
  · exact le_self_add
  next h =>
    unfold keep at h
    push_neg at h
    obtain ⟨k,hk,hx⟩ := h
    rw [zero_add]
    apply le_trans _ (ENNReal.le_tsum (f := fun j => loss a b n (j+l) x z) (k-l))
    rw [Nat.sub_add_cancel hk,Weq]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hx)]

def rate (a b : ℝ) := a*b/2 - a^2/4

def pairBound (a b : ℝ) (k : ℕ) :=
  ENNReal.ofReal (Real.exp (rate a b * scale k + a^2/4 * (2+2*Real.log 2+4*Real.log 3)))

theorem G_pair {a b : ℝ} (ha : 0 < a) {l n k : ℕ} (hl : l ≤ k) (hn : k ≤ n)
    {z y : Boundary} (hd : ‖z.val - y.val‖ ≤ delta k)
    (hs : delta (k+1) ≤ ‖z.val-y.val‖ ∨ n = k) :
    (∫⁻ x, G a b l n x z * G a b l n x y ∂Pstd) ≤ pairBound a b k := by
  let D := -a^2*scale n/2 + a/2*b*scale k
  let T := fun x => Real.exp (a/2 * X n x z + a/2 * X n x y + (-a/2) * X k x z + D)
  have hb (x) : G a b l n x z * G a b l n x y ≤ ENNReal.ofReal (T x) := by
    apply le_trans (mul_le_mul_of_nonneg_left (G_le a b l n x y) (zero_le (G a b l n x z)))
    unfold G
    split
    next hx =>
      rw [← ENNReal.ofReal_mul (Wpos _ _ _ _).le,Weq,Weq,← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      unfold T D
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (hx k hl) ha.le]
    next => simp
  apply le_trans (lintegral_mono hb)
  unfold T pairBound
  rw [exp_three]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have hd' : ‖y.val - z.val‖ ≤ delta k := by rw [norm_sub_rev]; exact hd
  have hz : ‖z.val - z.val‖ ≤ delta k := by simpa using (delta_pos k).le
  have hp : 0 ≤ a^2/4 := by positivity
  unfold D rate
  linarith only [mul_le_mul_of_nonneg_left (k_shell hs) hp,
    mul_le_mul_of_nonneg_left (k_lower hn hd') hp,
    mul_le_mul_of_nonneg_left (k_lower hn hz) hp]

end Barrier

end Chart
end DiskDet.Sobolev

