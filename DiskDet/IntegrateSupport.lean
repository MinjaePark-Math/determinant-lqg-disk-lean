import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrating a family of affine supports without differentiating eigenvectors -/
open Filter MeasureTheory Set Topology Asymptotics
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {F G m : ℝ → ℝ}

def Supports (F m : ℝ → ℝ) : Prop := ∀ a b, F a + (b-a) * m a ≤ F b

theorem Supports.monotone (h : Supports F m) : Monotone m := by
  intro a b hab
  rcases hab.eq_or_lt with e|hlt
  · rw [e]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [h a b,h b a]

theorem Supports.mesh (hf : Supports F m) (hg : Supports G m) (t : ℝ)
    (n : ℕ) : F (n*t) - F 0 - (G (n*t) - G 0) ≤ t * (m (n*t) - m 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [hf (n*t+t) (n*t),hg (n*t) (n*t+t)]

theorem Supports.compare (hf : Supports F m) (hg : Supports G m) :
    F 1 - F 0 ≤ G 1 - G 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((m 1 - m 0)/ε)
  have hp : (0:ℝ) < n := lt_of_le_of_lt
    (div_nonneg (sub_nonneg.mpr (hf.monotone zero_le_one)) hε.le) hn
  have h := hf.mesh hg (n:ℝ)⁻¹ n
  rw [mul_inv_cancel₀ hp.ne'] at h
  have he : (n:ℝ)⁻¹ * (m 1 - m 0) < ε := by
    rw [inv_mul_lt_iff₀ hp]
    exact (div_lt_iff₀ hε).mp hn
  linarith

theorem Supports.integrate (hf : Supports F m) : F 1 - F 0 = ∫ x in (0:ℝ)..1, m x := by
  have hm := hf.monotone
  let G (t : ℝ) := ∫ x in (0:ℝ)..t, m x
  have hi (a b : ℝ) : IntervalIntegrable m volume a b := hm.intervalIntegrable
  have hg : Supports G m := by
    intro a b
    have hs : G a + (∫ x in a..b, m x) = G b :=
      intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
    rw [← hs]
    apply add_le_add le_rfl
    rcases le_total a b with h|h
    · have he := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (c := m a)) (hi a b) (fun x hx => hm hx.1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using he
    · have he := intervalIntegral.integral_mono_on h (hi b a)
        (intervalIntegrable_const (c := m a)) (fun x hx => hm hx.2)
      rw [intervalIntegral.integral_const,smul_eq_mul] at he
      rw [intervalIntegral.integral_symm]
      linarith
  have h := le_antisymm (hf.compare hg) (hg.compare hf)
  simpa [G] using h

end DiskDet.Sobolev.Spectral

