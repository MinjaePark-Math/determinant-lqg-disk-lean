import DiskDet.SpectralSubspace
import DiskDet.FrequencyCount
import DiskDet.HeatDecay

/-! # A linear upper bound on the number of Dirichlet eigenvalues -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace
open scoped Real
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.count_bound : ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L →
    ∀ s : Finset ℕ, (∀ i ∈ s, S.eigen i ≤ L) → (s.card : ℝ) ≤ B * L := by
  classical
  obtain ⟨c,C,hC,hs,hb⟩ := weighted_coefficients hσ
  obtain ⟨a,ha,hg⟩ := S.gap
  let K := C + a⁻¹
  have hK : 0 < K := by unfold K; positivity
  have hstrict : C < K * (2*π) := by
    have hk : C < K := lt_add_of_pos_right _ (inv_pos.mpr ha)
    nlinarith [Real.pi_gt_three]
  refine ⟨18*K,by positivity,fun L hL s hl => ?_⟩
  rcases s.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  have hm : 1 ≤ K*L := by
    have ht : 1 ≤ a⁻¹ * L := (one_le_inv_mul₀ ha).mpr ((hg j).trans (hl j hj))
    unfold K
    nlinarith [mul_pos hC hL]
  obtain ⟨F,hF,hk⟩ := frequency_count hm
  let v : s → F → ℝ := fun i k => c k (S.basis i)
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g he i
    let x := S.vector s g
    have hz (k : Index) (hw : splitWeight k ≤ K*L) : c k x = 0 := by
      have ht := congrFun he (⟨k,hk k hw⟩ : F)
      simpa [x,System.vector,map_sum,Finset.sum_apply,v] using ht
    have hd := omitted_frequencies (hs x) (hb x) hz
    have hr : 2*π*‖x‖^2 ≤ L*‖weighted hσ x‖^2 := S.rayleigh s hl g
    have h0 : ‖x‖^2 = 0 := by
      by_contra hn
      have ht := mul_lt_mul_of_pos_right hstrict (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
      linarith [mul_le_mul_of_nonneg_left hr hK.le]
    unfold x at h0
    rw [S.vector_norm] at h0
    have hle := Finset.single_le_sum (f := fun j => (g j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have hcard := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hcard
  apply le_trans (show (s.card : ℝ) ≤ F.card by exact_mod_cast hcard)
  linarith

end DiskDet.Sobolev.Spectral

