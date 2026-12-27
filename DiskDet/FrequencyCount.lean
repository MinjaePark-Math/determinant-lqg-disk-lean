import DiskDet.SpectralPowers

/-! # A finite frequency box of linear size in the torus energy -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open FourierTrace

private def fromPair (p : ℤ × ℤ) : Freq := ![p.1,p.2]

private def box (n : ℕ) : Finset Freq :=
  let s := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (s ×ˢ s).image fromPair

private theorem box_card (n : ℕ) : (box n).card ≤ (2*n+1)^2 := by
  unfold box
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Int.card_Icc,show ((n : ℤ)+1 - -(n : ℤ)).toNat = 2*n+1 by omega]
  exact le_of_eq (sq _).symm

private theorem box_mem {L : ℝ} {m : Freq} (h : torusWeight m ≤ L) :
    m ∈ box ⌊Real.sqrt L⌋₊ := by
  have he (i : Fin 2) : (m i : ℝ)^2 ≤ L := by
    unfold torusWeight at h
    fin_cases i
    · change (m 0 : ℝ)^2 ≤ L
      linarith [sq_nonneg (m 1 : ℝ)]
    · change (m 1 : ℝ)^2 ≤ L
      linarith [sq_nonneg (m 0 : ℝ)]
  have ha (i : Fin 2) : |m i| ≤ (⌊Real.sqrt L⌋₊ : ℤ) := by
    have hd := Real.sqrt_le_sqrt (he i)
    rw [Real.sqrt_sq_eq_abs] at hd
    have ht : (m i).natAbs ≤ ⌊Real.sqrt L⌋₊ :=
      Nat.le_floor (by simpa using hd)
    rw [← Int.natCast_natAbs]
    exact_mod_cast ht
  apply Finset.mem_image.mpr
  refine ⟨(m 0,m 1),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (ha 0)),
    Finset.mem_Icc.mpr (abs_le.mp (ha 1))⟩,?_⟩
  funext i
  fin_cases i <;> rfl

theorem frequency_count {L : ℝ} (hL : 1 ≤ L) :
    ∃ F : Finset (Freq ⊕ Freq), (F.card : ℝ) ≤ 18*L ∧ ∀ k, splitWeight k ≤ L → k ∈ F := by
  let n := ⌊Real.sqrt L⌋₊
  refine ⟨(box n).disjSum (box n),?_,?_⟩
  · rw [Finset.card_disjSum]
    have hd : ((box n).card : ℝ) ≤ (2*(n : ℝ)+1)^2 := by exact_mod_cast box_card n
    have ht : (n : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg _)
    have hp := Real.one_le_sqrt.mpr hL
    have hm := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ)+1 by positivity)
      (show 2*(n:ℝ)+1 ≤ 3*Real.sqrt L by linarith) 2
    rw [mul_pow,Real.sq_sqrt (by linarith)] at hm
    push_cast
    linarith
  · rintro (m|m) hm
    · exact Finset.inl_mem_disjSum.mpr (box_mem hm)
    · exact Finset.inr_mem_disjSum.mpr (box_mem hm)

end DiskDet.Sobolev.Spectral

