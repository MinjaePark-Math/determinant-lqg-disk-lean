import DiskDet.BasisEnergy
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Square-summability of the Sobolev inclusion from either the Weyl asymptotic
or the min--max comparison with the Dirichlet spectrum of the containing square. -/

open Filter Topology
open scoped InnerProductSpace
namespace DiskDet.SpectralCutoff

private theorem reciprocal_sq_succ : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

/-- An eventual linear lower bound for the ordered positive spectrum suffices. -/
theorem reciprocal_sq_of_linear {L : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hlower : ∀ᶠ (k : ℕ) in atTop, a*((k:ℝ)+1) ≤ L k) : Summable (fun k => 1 / (L k)^2) := by
  apply Summable.of_norm_bounded_eventually (reciprocal_sq_succ.mul_left (1/a^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlower] with k hk
  have hpos : 0 < a*((k:ℝ)+1) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(L k)^2)]
  calc
    1 / (L k)^2 ≤ 1/(a*((k:ℝ)+1))^2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hpos)
      exact pow_le_pow_left₀ hpos.le hk 2
    _ = _ := by rw [mul_pow, one_div_mul_one_div]

/-- The two-dimensional Weyl asymptotic gives the square-summability estimate. -/
theorem reciprocal_sq_of_weyl {L : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun k => L k / ((k:ℝ)+1)) atTop (𝓝 a)) :
    Summable (fun k => 1 / (L k)^2) := by
  apply reciprocal_sq_of_linear (half_pos ha)
  filter_upwards [h.eventually_const_lt (half_lt_self ha)] with k hk
  exact ((lt_div_iff₀ (by positivity)).mp hk).le

/-- The containing square has eigenvalues proportional to m²+n².  We compare
their reciprocal squares to the product of two convergent one-dimensional series. -/
theorem square_reciprocal_sq : Summable (fun k : ℕ × ℕ =>
    1 / (((k.1:ℝ)+1)^2 + ((k.2:ℝ)+1)^2)^2) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (reciprocal_sq_succ.mul_of_nonneg
    reciprocal_sq_succ (fun _ => by positivity) (fun _ => by positivity))
  intro k
  let m := (k.1:ℝ)+1
  let n := (k.2:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hmn : m*n ≤ m^2+n^2 := by nlinarith [sq_nonneg (m-n), mul_pos hm hn]
  change 1 / (m^2+n^2)^2 ≤ 1/m^2 * (1/n^2)
  rw [one_div_mul_one_div, ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (mul_pos hm hn).le hmn 2)

/-- Min--max need only supply an injective assignment of positive square modes
to the disk eigenvalues in increasing order, with the usual square lower bound. -/
theorem reciprocal_sq_of_square {L : ℕ → ℝ} (e : ℕ ↪ ℕ × ℕ)
    (h : ∀ k, (Real.pi^2/4)*((((e k).1:ℝ)+1)^2 + (((e k).2:ℝ)+1)^2) ≤ L k) :
    Summable (fun k => 1/(L k)^2) := by
  let c := Real.pi^2/4
  have hc : 0 < c := by dsimp [c]; positivity
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((square_reciprocal_sq.comp_injective e.injective).mul_left (1/c^2))
  intro k
  let t := (((e k).1:ℝ)+1)^2 + (((e k).2:ℝ)+1)^2
  have ht : 0 < t := by dsimp [t]; positivity
  change 1/(L k)^2 ≤ 1/c^2 * (1/t^2)
  rw [one_div_mul_one_div, ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (mul_pos hc ht).le (h k) 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In the paper's energy convention, the weak eigenfunction equation identifies
the inclusion into the dual on each energy-normalized eigenfunction. -/
theorem eigenfunction_dual_norm (T : E →L[ℝ] StrongDual ℝ E) {u : E} (hu : ‖u‖ = 1)
    {L : ℝ} (hL : 0 < L) (ht : ∀ f, T u f = (2*Real.pi/L)*⟪u,f⟫_ℝ) :
    ‖T u‖ = 2*Real.pi/L := by
  have he : T u = (2*Real.pi/L) • InnerProductSpace.toDual ℝ E u := by
    ext f
    exact ht f
  rw [he, norm_smul, (InnerProductSpace.toDual ℝ E).norm_map, hu, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The square comparison supplies the trace bound in every energy basis.
The singular-value formula is required only in the spectral basis. -/
theorem sobolev_hasSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {I : Type*} (T : E →L[ℝ] K) (u : HilbertBasis ℕ ℝ E)
    (b : HilbertBasis I ℝ E) {L : ℕ → ℝ} (e : ℕ ↪ ℕ × ℕ)
    (h : ∀ k, (Real.pi^2/4)*((((e k).1:ℝ)+1)^2 + (((e k).2:ℝ)+1)^2) ≤ L k)
    (hu : ∀ k, ‖T (u k)‖ = 2*Real.pi / L k) :
    HasSum (fun j => ‖T (b j)‖^2) (∑' k, (2*Real.pi/L k)^2) := by
  have hs := (reciprocal_sq_of_square e h).mul_left ((2*Real.pi)^2)
  have he : (fun k => ‖T (u k)‖^2) = fun k => (2*Real.pi)^2 * (1/(L k)^2) := by
    funext k; rw [hu k, div_pow]; ring
  have H := BasisEnergy.hasSum_of_basis T u b (he ▸ hs)
  simpa only [hu] using H

end DiskDet.SpectralCutoff
