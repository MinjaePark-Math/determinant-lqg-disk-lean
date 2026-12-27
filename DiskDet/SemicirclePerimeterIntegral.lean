import DiskDet.ModeChangeParameters
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The perimeter change of variables as an identity of integrals
All tests are nonnegative and can have infinite integral. Keeping both
the additive constant and the perimeter allows joint tests of the field,
the length measure and the marked points. -/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open ModeChange (speed boundaryCharge)

variable {ℓ s a : ℝ}

theorem perimeter_substitution (hℓ : 0 < ℓ) (hs : 0 < s) (r : ℝ)
    (f : ℝ → ℝ → ℝ≥0∞) :
    (∫⁻ c : ℝ, ENNReal.ofReal (exp (-r * s * c)) * f c (ℓ * exp (s*c))) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (ℓ ^ r / s * L ^ (-1-r)) *
        f ((log L - log ℓ) / s) L := by
  let g := fun c => ℓ * exp (s*c)
  have hg (c) : 0 < g c := mul_pos hℓ (exp_pos _)
  have hi (c) : (log (g c) - log ℓ) / s = c := by
    unfold g
    rw [log_mul hℓ.ne' (exp_pos _).ne',
      log_exp,add_sub_cancel_left,mul_div_cancel_left₀ _ hs.ne']
  have hj : InjOn g univ := fun c _ d _ e => by
    simpa only [hi] using congrArg (fun L => (log L - log ℓ) / s) e
  have hr : g '' univ = Ioi 0 := by
    ext L
    constructor
    · rintro ⟨c,_,rfl⟩
      exact hg c
    · intro hL
      refine ⟨(log L - log ℓ)/s,mem_univ _,?_⟩
      unfold g
      rw [mul_div_cancel₀ _ hs.ne',exp_sub,exp_log (mem_Ioi.mp hL),exp_log hℓ,
        mul_div_cancel₀ _ hℓ.ne']
  have hd (c : ℝ) (_ : c ∈ univ) : HasDerivWithinAt g (s * g c) univ c := by
    apply HasDerivAt.hasDerivWithinAt
    convert ((((hasDerivAt_id' c).const_mul s).exp).const_mul ℓ) using 1
    unfold g
    ring
  rw [← hr,lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hj,
    Measure.restrict_univ]
  apply lintegral_congr
  intro c
  have je : ℓ ^ r / s * (g c) ^ (-1-r) * (s * g c) = exp (-r * s * c) := by
    have he := ModeChange.length_jacobian hℓ hs 0 (-r) c
    simpa only [g,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
      zero_sub,neg_neg,sub_zero] using he
  rw [hi,abs_of_pos (mul_pos hs (hg c)),← mul_assoc,mul_comm (ENNReal.ofReal (s * g c)),
    ← ENNReal.ofReal_mul (by have := hg c; positivity),je]

theorem weyl_perimeter_integral (hℓ : 0 < ℓ) (ha : 0 < a) (k : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) :
    let q := boundaryCharge a
    let t := speed q a
    let r := 1 + 4/a^2 - k
    (∫⁻ c : ℝ, ENNReal.ofReal (exp ((k*t - q^2)*c)) * f c (ℓ * exp (t*c))) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (ℓ ^ r / t * L ^ (-1-r)) *
        f ((log L - log ℓ) / t) L := by
  intro q t r
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) (ModeChange.charge_lower ha)
  have ht : 0 < t := div_pos (mul_pos ha hq) (by norm_num)
  have he : -r*t = k*t - q^2 := by
    rw [show r = q^2/t - k from (ModeChange.length_exponent ha k).symm]
    field_simp
    ring
  rw [← he]
  exact perimeter_substitution hℓ ht r f

theorem strip_perimeter_integral (hℓ : 0 < ℓ) (ha : 0 < a)
    (f : ℝ → ℝ → ℝ≥0∞) :
    let q := boundaryCharge a
    (∫⁻ c : ℝ, ENNReal.ofReal (exp ((a-q)*c)) * f c (ℓ * exp (a/2*c))) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (2/a * ℓ ^ (2*q/a-2) * L ^ (1-2*q/a)) *
        f ((log L - log ℓ) / (a/2)) L := by
  intro q
  have h := perimeter_substitution hℓ (half_pos ha) (2*q/a-2) f
  rw [show -(2*q/a-2)*(a/2) = a-q by field_simp; ring,
    show -1-(2*q/a-2) = 1-2*q/a by ring,
    show ℓ ^ (2*q/a-2) / (a/2) = 2/a * ℓ ^ (2*q/a-2) by field_simp] at h
  exact h

/-- Forget the two marks and undo the size bias in Lemma B.2. -/
theorem strip_unmarked_integral (hℓ : 0 < ℓ) (ha : 0 < a)
    (f : ℝ → ℝ → ℝ≥0∞) :
    let q := boundaryCharge a
    (∫⁻ c : ℝ, ENNReal.ofReal (exp ((a-q)*c)) *
        (ENNReal.ofReal ((ℓ * exp (a/2*c)) ^ (-(2:ℝ))) * f c (ℓ * exp (a/2*c)))) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (2/a * ℓ ^ (2*q/a-2) * L ^ (-2-4/a^2)) *
        f ((log L - log ℓ) / (a/2)) L := by
  intro q
  have he : 1-2*q/a + -(2:ℝ) = -2-4/a^2 := by
    unfold q boundaryCharge
    field_simp
    ring
  refine (strip_perimeter_integral hℓ ha
    (fun c L => ENNReal.ofReal (L ^ (-(2:ℝ))) * f c L)).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have hpos : 0 < L := hL
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_assoc,
    ← Real.rpow_add hpos,he]


end DiskDet.Semicircle
end
