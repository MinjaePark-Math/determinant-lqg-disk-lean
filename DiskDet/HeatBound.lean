import DiskDet.SpectralCount

/-! # A global inverse-time estimate for the Dirichlet heat trace -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.heat_upper : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → S.heat t ≤ K / t := by
  obtain ⟨B,hB,hc⟩ := S.count_bound
  let w (n : ℕ) := ((n:ℝ)+1)*Real.exp (-(n:ℝ))
  have hw : Summable w := by
    simpa only [w,add_mul,one_mul,pow_one,neg_one_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (r:=1) zero_lt_one).add Real.summable_exp_neg_nat
  have hp (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  refine ⟨B * (∑' n, w n) + 1, by have : 0 ≤ ∑' n, w n := tsum_nonneg hp; positivity, fun t ht => ?_⟩
  let g (i : ℕ) := ⌊S.eigen i * t⌋₊
  apply (S.heat_series ht).summable.tsum_le_of_sum_le
  intro s
  calc
    _ ≤ ∑ i ∈ s, Real.exp (-(g i:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [neg_mul,Real.exp_le_exp]
      exact neg_le_neg (Nat.floor_le (mul_pos (S.pos i) ht).le)
    _ = ∑ n ∈ s.image g, ((s.filter (fun i => g i = n)).card : ℝ) * Real.exp (-(n:ℝ)) := by
      simpa only [nsmul_eq_mul] using Finset.sum_comp (s := s) (fun n : ℕ => Real.exp (-(n:ℝ))) g
    _ ≤ ∑ n ∈ s.image g, B/t * w n := by
      apply Finset.sum_le_sum
      intro n _
      have h := hc (((n:ℝ)+1)/t) (by positivity) (s.filter (fun i => g i = n)) (by
        intro i hi
        rw [le_div_iff₀ ht,← (Finset.mem_filter.mp hi).2]
        exact (Nat.lt_floor_add_one (S.eigen i*t)).le)
      apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
      unfold w
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (hw.sum_le_tsum (s.image g) (fun n _ => hp n))
        (show 0 ≤ B/t by positivity)).trans
      field_simp
      linarith

theorem System.heat_small : S.heatC =O[𝓝[>] 0] (fun t : ℝ => t ^ (-1 : ℝ)) := by
  obtain ⟨K,_,hk⟩ := S.heat_upper
  refine isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [System.heatC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    ((S.heat_series ht').nonneg fun _ => (Real.exp_pos _).le),
    Real.norm_eq_abs,Real.rpow_neg_one,abs_of_pos (inv_pos.mpr ht'),← div_eq_mul_inv]
  exact hk t ht'

theorem System.mellin_converges {s : ℂ} (hs : 1 < s.re) : MellinConvergent S.heatC s := by
  obtain ⟨a,ha,he⟩ := S.heat_decay
  exact mellinConvergent_of_isBigO_rpow_exp ha
    (S.heat_continuous.locallyIntegrableOn measurableSet_Ioi) he S.heat_small hs

end DiskDet.Sobolev.Spectral

