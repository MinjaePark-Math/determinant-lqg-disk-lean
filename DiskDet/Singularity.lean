import DiskDet.Loops
import DiskDet.SequenceLaw

/-! # Almost sure decay of the normalized scalar weight

The normalized finite weights change the Gaussian product laws exactly. At distinct
precisions their almost sure exponential decay precludes a positive limiting density.
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

noncomputable section

namespace DiskDet.Singularity

open Gaussian SequenceLaw

/-- The almost sure exponential rate of the cutoff likelihood at precision ratio r. -/
def rate (r : ℝ) := (Real.log r + 1 - r) / 2

theorem rate_neg {r : ℝ} (hr : 0 < r) (hne : r ≠ 1) : rate r < 0 := by
  unfold rate
  linarith [Real.log_lt_sub_one_of_pos hr hne]

private theorem cutoff_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) (x : ℕ → ℝ) :
    (cutoff n p q x).toReal =
      (q/p)^n * Real.exp ((p^2-q^2) * energy (firstModes n x) / 2) := by
  unfold cutoff
  rw [likelihood_formula, sub_zero, ← sub_mul, ENNReal.toReal_ofReal]
  positivity

private theorem cutoff_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) (x : ℕ → ℝ) :
    0 < (cutoff n p q x).toReal := by rw [cutoff_real hp hq]; positivity

private theorem log_per_mode {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) :
    Real.log (cutoff n p q x).toReal / n =
      Real.log (q/p) + (p^2-q^2)/2 * Loops.secondMoment n x := by
  rw [cutoff_real hp hq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp]
  unfold energy firstModes Loops.secondMoment
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ^ 2)]
  field_simp

/-- Under the source law the normalized log-likelihood converges almost surely
to one half of log r + 1 - r, with r the target-to-source precision ratio. -/
theorem log_rate_ae {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∀ᵐ x ∂source p, Tendsto (fun n : ℕ => Real.log (cutoff n p q x).toReal / n) atTop
      (𝓝 (rate ((q/p)^2))) := by
  have hs := Loops.secondMoment_gaussian_ae (variance p)
  change ∀ᵐ x ∂source p, _ at hs
  filter_upwards [hs] with x hx
  have he : rate ((q/p)^2) = Real.log (q/p) + (p^2-q^2)/2 * (variance p : ℝ) := by
    rw [rate, Real.log_pow]
    change _ = _ + _ * (p^2)⁻¹
    field_simp
    ring
  rw [he]
  apply (tendsto_const_nhds.add (hx.const_mul _)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (log_per_mode hp hq hn x).symm

private theorem precision_ratio_ne_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    (q/p)^2 ≠ 1 := by
  intro h
  have hr : 0 < q/p := div_pos hq hp
  have hratio : q/p = 1 := by nlinarith [sq_nonneg (q/p-1)]
  exact hne ((div_eq_one_iff_eq hp.ne').mp hratio).symm

/-- At distinct charges the actual normalized cutoff converges to zero almost surely. -/
theorem cutoff_tendsto_zero_ae {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    ∀ᵐ x ∂source p, Tendsto (fun n => (cutoff n p q x).toReal) atTop (𝓝 0) := by
  filter_upwards [log_rate_ae hp hq] with x hx
  have hneg := rate_neg (sq_pos_of_pos (div_pos hq hp)) (precision_ratio_ne_one hp hq hne)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_neg hneg hx
  apply (Real.tendsto_exp_atBot.comp h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change Real.exp ((n : ℝ) * (Real.log (cutoff n p q x).toReal / n)) = _
  have hcancel : (n : ℝ) * (Real.log (cutoff n p q x).toReal / n) =
      Real.log (cutoff n p q x).toReal := by field_simp
  rw [hcancel, Real.exp_log (cutoff_pos hp hq n x)]

/-- The infinite source and target concentrate on disjoint measurable sets whenever
the positive background charges differ. -/
theorem source_mutuallySingular {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    (source p).MutuallySingular (source q) := by
  apply Loops.coordinateLaw_mutuallySingular
  intro he
  have h := congrArg (fun v : NNReal => (v : ℝ)) he
  change (p ^ 2)⁻¹ = (q ^ 2)⁻¹ at h
  have hsq := inv_injective h
  exact hne (by nlinarith [sq_nonneg (p-q)])

end DiskDet.Singularity
