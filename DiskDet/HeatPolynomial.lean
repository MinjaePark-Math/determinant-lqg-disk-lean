import DiskDet.UniformSpectrum
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Polynomial approximation of the weighted heat functional on the reciprocal spectrum -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Polynomial

def profile (t x : ℝ) : ℝ := (x⁻¹)^2 * Real.exp (-x⁻¹*t)

theorem profile_bound {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    profile t x ≤ 6*x/t^3 := by
  rcases hx.eq_or_lt with h|hp
  · simp [profile,← h]
  have h := Real.pow_div_factorial_le_exp _ (mul_pos (inv_pos.mpr hp) ht).le 3
  norm_num [Nat.factorial] at h
  rw [profile,neg_mul,Real.exp_neg]
  field_simp
  rw [inv_mul_eq_div] at h
  field_simp at h
  linarith

theorem profile_continuous {t : ℝ} (ht : 0 < t) : ContinuousOn (profile t) (Ici 0) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    have hu : Tendsto (fun x : ℝ => 6*x/t^3) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => 6*x/t^3) := by fun_prop
      simpa only [mul_zero,zero_div] using hc.continuousWithinAt (s := Ici 0) (x := 0) |>.tendsto
    change Tendsto (profile t) (𝓝[≥] 0) (𝓝 (profile t 0))
    rw [show profile t 0 = 0 by simp [profile]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact profile_bound ht hu
  exact (show ContinuousAt (profile t) x by unfold profile; fun_prop (disch := assumption)).continuousWithinAt

theorem profile_approx {t : ℝ} (ht : 0 < t) :
    ∃ q : ℕ → ℝ[X], ∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) n,
      |(q n).eval x - profile t x| < 1 / ((n : ℝ)+1) := by
  have h (n : ℕ) := exists_polynomial_near_of_continuousOn 0 n (profile t)
    ((profile_continuous ht).mono Icc_subset_Ici_self) (1/((n:ℝ)+1)) (by positivity)
  exact ⟨fun n => (h n).choose,fun n => (h n).choose_spec⟩

end DiskDet.Sobolev.Spectral

