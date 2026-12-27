import DiskDet.RealRadiusKernel

/-! # Barrier estimates with arbitrary terminal radii and fixed grid barriers -/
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

namespace Arbitrary

open scoped Classical
theorem weight_eq (a : ℝ) (n : Radius) (x : ℕ → ℝ) (z : Boundary) :
    weightAt a n x z = Real.exp (a / 2 * value n x z - a^2 * clock n / 4) := rfl

theorem exp_three (n m : Radius) (k : ℕ) (z y w : Boundary) (a b c d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * value n x z + b * value m x y + c * X k x w + d)) ∂Pstd) =
    ENNReal.ofReal (Real.exp (a^2 * clock n + b^2 * clock m + c^2 * scale k +
      a*b*K (pt n z) (pt m y) + a*c*K (pt n z) (V k w) + b*c*K (pt m y) (V k w) + d)) := by
  let p : Fin 3 → D := ![pt n z,pt m y,V k w]
  let q : Fin 3 → ℝ := ![a,b,c]
  let L (x : ℕ → ℝ) := a * value n x z + b * value m x y + c * X k x w
  let t := a^2 * clock n + b^2 * clock m + c^2 * scale k +
    a*b*K (pt n z) (pt m y) + a*c*K (pt n z) (V k w) + b*c*K (pt m y) (V k w)
  have hz (i : Fin 3) (_ : i ∈ Finset.univ) : ‖(p i).val‖ < 1 :=
    mem_ball_zero_iff.mp (p i).property
  have hs (u v : D) : K u v = K v u := by
    rw [← Neumann.kernel_pairing,← Neumann.kernel_pairing,real_inner_comm]
  have he : (∑ i : Fin 3, ∑ j : Fin 3, q i * q j * K (p i) (p j)) = 2 * t := by
    simp [Fin.sum_univ_succ,p,q,diag,diag_r]
    rw [hs (pt m y) (pt n z),hs (V k w) (pt n z),hs (V k w) (pt m y)]
    unfold t
    ring
  have h := linear_variance _ q (fun i => (p i).val) hz
  rw [he] at h
  have ht : 0 ≤ t := by linarith [hasSum_le (fun _ => sq_nonneg _) hasSum_zero h]
  have hL : (Pstd).map L = gaussianReal 0 (2 * t).toNNReal := by
    rw [← he,← field_linear_gaussian _ q (fun i => (p i).val) hz]
    apply Measure.map_congr
    filter_upwards [clean_ae] with x hx
    simp [L,X,value,fourier,V,pt,hx,p,q,Fin.sum_univ_succ,add_assoc]
  have hW (x : ℕ → ℝ) :
      Real.exp (a * value n x z + b * value m x y + c * X k x w + d) =
        Real.exp (t+d) * weight 2 t (L x) := by
    unfold weight L
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mean_weight ht hL 2,mul_one]


def G (a b : ℝ) (l : ℕ) (n : Radius) (x : ℕ → ℝ) (z : Boundary) : ℝ≥0∞ :=
  if keep b l x z then ENNReal.ofReal (weightAt a n x z) else 0

theorem Gmeas (a b : ℝ) (l : ℕ) (n : Radius) : Measurable (Function.uncurry (G a b l n)) := by
  have hk : MeasurableSet {p : (ℕ → ℝ) × Boundary | keep b l p.1 p.2} := by
    simp only [keep,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (Xmeas k) measurable_const
  exact Measurable.ite hk (weight_meas a n).ennreal_ofReal measurable_const

theorem G_le (a b : ℝ) (l : ℕ) (n : Radius) (x : ℕ → ℝ) (z : Boundary) :
    G a b l n x z ≤ ENNReal.ofReal (weightAt a n x z) := by
  unfold G
  split <;> simp

def loss (a b : ℝ) (n : Radius) (k : ℕ) (x : ℕ → ℝ) (z : Boundary) :=
  ENNReal.ofReal (Real.exp (a/2 * value n x z + 0 * value n x z + (b-a)/2 * X k x z +
    (-a^2*clock n/4 - (b-a)/2 * b * scale k)))

theorem loss_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : Radius) (k : ℕ) (z : Boundary) :
    (∫⁻ x, loss a b n k x z ∂Pstd) ≤ lossBound a b k := by
  unfold loss lossBound
  rw [exp_three]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (k_scale n k z z)
    (show 0 ≤ a/2 * ((b-a)/2) by have := sub_pos.mpr hab; positivity)
  linarith only [h]

theorem G_loss {a b : ℝ} (hab : a < b) (l : ℕ) (n : Radius) (x : ℕ → ℝ) (z : Boundary) :
    ENNReal.ofReal (weightAt a n x z) ≤ G a b l n x z + ∑' j, loss a b n (j+l) x z := by
  unfold G
  split
  · exact le_self_add
  next h =>
    unfold keep at h
    push_neg at h
    obtain ⟨k,hk,hx⟩ := h
    rw [zero_add]
    apply le_trans _ (ENNReal.le_tsum (f := fun j => loss a b n (j+l) x z) (k-l))
    rw [Nat.sub_add_cancel hk,weightAt,density,weight]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    change a / 2 * value n x z - a ^ 2 * clock n / 4 ≤ _
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hx)]


theorem mixed_bound {a b : ℝ} (ha : 0 < a) {l k : ℕ} {n m : Radius} (hl : l ≤ k)
    (hn : width n ≤ delta k) (hm : width m ≤ delta k)
    {z y : Boundary} (hd : ‖z.val - y.val‖ ≤ delta k)
    (hs : K (pt n z) (pt m y) ≤ 2 * scale k + 2 + 2 * Real.log 2) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) ≤ pairBound a b k := by
  let D := -a^2*clock n/4 -a^2*clock m/4 + a/2*b*scale k
  let T := fun x => Real.exp (a/2 * value n x z + a/2 * value m x y + (-a/2) * X k x z + D)
  have hb (x) : G a b l n x z * G a b l m x y ≤ ENNReal.ofReal (T x) := by
    apply le_trans (mul_le_mul_of_nonneg_left (G_le a b l m x y) (zero_le (G a b l n x z)))
    unfold G
    split
    next hx =>
      rw [weight_eq,weight_eq,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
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
  linarith only [mul_le_mul_of_nonneg_left (hs) hp,
    mul_le_mul_of_nonneg_left (k_lower hm hd') hp,
    mul_le_mul_of_nonneg_left (k_lower hn hz) hp]




end Arbitrary

end Barrier

end Chart
end DiskDet.Sobolev

