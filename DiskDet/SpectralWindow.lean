import DiskDet.InsertedHeat

/-! # Finite spectral windows and the strict Rayleigh inequality -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real RealInnerProductSpace
variable {σ τ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {hτ : ContDiff ℝ ∞ τ}
  (S : System hσ) (T : System hτ)

theorem System.window_finite (L : ℝ) : {i | S.eigen i ≤ L}.Finite := by
  have he := (S.heat_series zero_lt_one).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (Real.exp_pos (-L)))
  simp only [mul_one,Real.exp_lt_exp,neg_lt_neg_iff] at he
  simpa only [not_lt] using eventually_cofinite.mp he

def System.window (L : ℝ) : Finset ℕ := (S.window_finite L).toFinset

@[simp] theorem System.mem_window {L : ℝ} {i : ℕ} :
    i ∈ S.window L ↔ S.eigen i ≤ L :=
  (S.window_finite L).mem_toFinset

theorem System.above_window {L : ℝ} {x : H0} (hx : x ≠ 0)
    (hz : ∀ i ∈ T.window L, ⟪x,T.basis i⟫ = 0) :
    L * ‖weighted hτ x‖^2 < 2*π * ‖x‖^2 := by
  have hp : HasSum (fun i => ⟪x,T.basis i⟫^2) (‖x‖^2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine (T.basis.hasSum_inner_mul_inner x x).congr_fun fun i => ?_
    rw [real_inner_comm (T.basis i),sq]
  obtain ⟨k,hk⟩ : ∃ i, ⟪x,T.basis i⟫ ≠ 0 := by
    by_contra! h
    have e := hp.tsum_eq
    simp only [h,sq,mul_zero,tsum_zero] at e
    exact (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hx)).ne e
  have hlt (i : ℕ) (hi : ⟪x,T.basis i⟫ ≠ 0) :
      L * (⟪x,T.basis i⟫^2 * (T.eigen i)⁻¹) < ⟪x,T.basis i⟫^2 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (T.pos i),mul_comm L]
    exact mul_lt_mul_of_pos_left (lt_of_not_ge fun h => hi (hz i (T.mem_window.mpr h)))
      (sq_pos_of_ne_zero hi)
  have hm := (T.row_mass x).mul_left L
  have e := hasSum_lt (i := k) (fun i => by
    by_cases hi : ⟪x,T.basis i⟫ = 0
    · simp [hi]
    exact (hlt _ hi).le) (hlt k hk) hm hp
  rw [resolvent_form,real_inner_self_eq_norm_sq] at e
  field_simp at e
  linarith

end DiskDet.Sobolev.Spectral

