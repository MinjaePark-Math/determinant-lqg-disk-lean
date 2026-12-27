import DiskDet.ModeChange

/-! # Boundary parameter, perimeter exponents and unchanged boundary -/
namespace DiskDet.ModeChange
noncomputable section

def boundaryCharge (β : ℝ) : ℝ := 2 / β + β / 2

theorem charge_lower {β : ℝ} (h : 0 < β) : 2 ≤ boundaryCharge β := by
  unfold boundaryCharge
  field_simp
  nlinarith [sq_nonneg (β - 2)]

theorem charge_antitone : StrictAntiOn boundaryCharge (Set.Ioc 0 2) := by
  intro x hx y hy hxy
  have h₁ := hx.1
  have h₂ := hy.1
  have hu := hy.2
  have h : x * y < 4 := by
    calc
      _ < y * y := mul_lt_mul_of_pos_right hxy h₂
      _ ≤ 2 * 2 := mul_self_le_mul_self h₂.le hu
      _ = 4 := by norm_num
  unfold boundaryCharge
  field_simp
  linarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)]

/-- Equation (beta), including the endpoint and uniqueness on the physical branch. -/
theorem beta_iff (Q : ℝ) :
    (∃! β : ℝ, β ∈ Set.Ioc 0 2 ∧ boundaryCharge β = Q) ↔ 2 ≤ Q := by
  constructor
  · rintro ⟨β, ⟨hβ, rfl⟩, _⟩
    exact charge_lower hβ.1
  · intro hQ
    let s := Real.sqrt (Q ^ 2 - 4)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = Q ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hp : 0 < Q - s := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ s - Q by linarith) (show 0 ≤ s + Q by linarith)]
    have hu : Q - s ≤ 2 := by
      by_contra! hn
      nlinarith [mul_pos (show 0 < Q - 2 - s by linarith)
        (show 0 < Q - 2 + s by linarith)]
    have hc : boundaryCharge (Q - s) = Q := by
      unfold boundaryCharge
      field_simp
      nlinarith
    refine ⟨Q - s, ⟨⟨hp, hu⟩, hc⟩, ?_⟩
    rintro β ⟨hβ, hb⟩
    exact charge_antitone.injOn hβ ⟨hp, hu⟩ (hb.trans hc.symm)

/-- The factor relating Weyl shifts to changes in perimeter. -/
theorem speed_eq {β : ℝ} (h : 0 < β) :
    speed (boundaryCharge β) β = 1 + β ^ 2 / 4 := by
  unfold speed boundaryCharge
  field_simp
  ring

theorem length_exponent {β : ℝ} (h : 0 < β) (k : ℕ) :
    boundaryCharge β ^ 2 / speed (boundaryCharge β) β - k = 1 + 4 / β ^ 2 - k := by
  have hq : 0 < boundaryCharge β := lt_of_lt_of_le (by norm_num) (charge_lower h)
  unfold speed
  rw [sq (boundaryCharge β)]
  field_simp
  unfold boundaryCharge
  field_simp
  ring

/-- The pointwise Jacobian in (unmarked-length) after substituting
L = ℓ exp(s c). The factor s L is the derivative with respect to c. -/
theorem length_jacobian {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (Q k c : ℝ) :
    let L := ℓ * Real.exp (s * c)
    let r := Q ^ 2 / s - k
    (ℓ ^ r / s) * L ^ (-1 - r) * (s * L) = Real.exp ((k * s - Q ^ 2) * c) := by
  intro L r
  have hL : 0 < L := mul_pos hℓ (Real.exp_pos _)
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (Real.exp_pos _))
  rw [Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) hs.ne', Real.log_rpow hℓ, Real.log_rpow hL,
    Real.log_mul hs.ne' hL.ne']
  unfold L r
  rw [Real.log_mul hℓ.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- If the charges on the boundary coincide and both use the same function
of β for the perimeter correction, the full weight reduces to the bulk power. -/
theorem same_boundary {N K : ℕ} (ζ : ℂ) (a b : Charges)
    (ha : a.β ∈ Set.Ioc 0 2) (hb : b.β ∈ Set.Ioc 0 2)
    (ha' : boundaryCharge a.β = a.r) (hb' : boundaryCharge b.β = b.r) (h : a.r = b.r)
    (Z : ℝ → (Fin K → ℝ) → ℝ) (hp : ∀ x, 0 < Z a.β x) (z : Block N K) :
    weight ζ a b (Z a.β) (Z b.β) z =
      Gaussian.anomaly z.1 ^ (3 * (b.q ^ 2 - a.q ^ 2)) := by
  have he := charge_antitone.injOn hb ha (hb'.trans (h.symm.trans ha'.symm))
  simp [weight, gaussianWeight, he, h, (hp z.2).ne']

end
end DiskDet.ModeChange
