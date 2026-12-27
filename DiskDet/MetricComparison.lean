import DiskDet.SpectralWindow
import DiskDet.MultiplierValues

/-! # Monotonicity with multiplicity under metric comparison -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real RealInnerProductSpace
variable {σ τ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {hτ : ContDiff ℝ ∞ τ}
  (S : System hσ) (T : System hτ)

theorem weighted_compare {b : ℝ} (h : ∀ z ∈ D, σ z ≤ τ z + b) (x : H0) :
    ‖weighted hσ x‖^2 ≤ Real.exp (2*b) * ‖weighted hτ x‖^2 := by
  rw [two_mul,Real.exp_add,← sq,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weighted_values hσ x,weighted_values hτ x] with z hs ht
  rw [hs.1,ht.1]
  by_cases hz : z ∈ D
  · rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.abs_exp,Real.norm_eq_abs (Real.exp _),
      Real.abs_exp,← mul_assoc,mul_comm (Real.exp b),← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h z hz)) (norm_nonneg _)
  · simp [hs.2 hz]

theorem System.compare_count {b L : ℝ} (h : ∀ z ∈ D, σ z ≤ τ z + b)
    (hL : 0 < L) (s : Finset ℕ) (hs : ∀ i ∈ s, S.eigen i ≤ L) :
    s.card ≤ (T.window (Real.exp (2*b) * L)).card := by
  classical
  let F := T.window (Real.exp (2*b)*L)
  let v : s → F → ℝ := fun i j => ⟪S.basis i,T.basis j⟫
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g he i
    let x := S.vector s g
    have hz (k : ℕ) (hk : k ∈ F) : ⟪x,T.basis k⟫ = 0 := by
      have ht := congrFun he (⟨k,hk⟩ : F)
      simpa [x,System.vector,sum_inner,real_inner_smul_left,Finset.sum_apply,v] using ht
    have hx : x = 0 := by
      by_contra hn
      have ht := T.above_window hn hz
      have hr : 2*π*‖x‖^2 ≤ L*‖weighted hσ x‖^2 := S.rayleigh s hs g
      have hc := weighted_compare (hσ := hσ) (hτ := hτ) h x
      linarith [mul_le_mul_of_nonneg_left hc hL.le]
    have h0 : ‖S.vector s g‖^2 = 0 := by rw [show S.vector s g = 0 from hx,norm_zero]; norm_num
    rw [S.vector_norm] at h0
    have hle := Finset.single_le_sum (f := fun j => (g j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have hcard := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hcard
  exact hcard

theorem System.count_mono {L : ℝ} (h : ∀ z ∈ D, σ z ≤ τ z) (hL : 0 < L) :
    (S.window L).card ≤ (T.window L).card := by
  simpa using S.compare_count T (b := 0) (by simpa using h) hL (S.window L)
    (fun i hi => S.mem_window.mp hi)

end DiskDet.Sobolev.Spectral

