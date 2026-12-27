import DiskDet.ZetaNumerator

/-! # Meromorphic continuation from the three leading heat coefficients -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


theorem gamma_shift : AnalyticOnNhd ℂ (fun s => Complex.Gamma (s+1)) strip := by
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro s hs
  change -(1/2) < s.re at hs
  have hd := Complex.differentiableAt_Gamma (s+1) (by
    intro n e
    have h := congrArg Complex.re e
    rw [Complex.add_re,Complex.one_re,Complex.neg_re,Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (hd.comp s (differentiableAt_id.add_const (1 : ℂ))).differentiableWithinAt

theorem gamma_shift_ne {s : ℂ} (hs : s ∈ strip) : Complex.Gamma (s+1) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  change -(1/2) < s.re at hs
  rw [Complex.add_re,Complex.one_re]
  linarith

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {S : System hσ} {P : Coeff}

/-- Multiplication by the pole polynomial regularizes the two power terms.
Multiplication by s cancels the constant heat coefficient's pole at zero. -/
def System.numerator (h : S.Expansion P) : S.Numerator where
  fn s := (poles s * (s * mellin (S.remainder P) s + P.value) +
    s * ((s-1/2) * P.area + (s-1) * P.rim)) / Complex.Gamma (s+1)
  regular := by
    intro z hz
    have hi : AnalyticAt ℂ (fun s => s) z := analyticAt_id
    exact ((poles_analytic z |>.mul ((hi.mul (System.remainder_analytic h z hz)).add
      analyticAt_const)).add (hi.mul (((hi.sub analyticAt_const).mul analyticAt_const).add
      ((hi.sub analyticAt_const).mul analyticAt_const)))).div
        (gamma_shift z hz) (gamma_shift_ne hz)
  agrees := by
    intro s hs
    have hs0 : s ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
    have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (by intro e; simp [e] at hs)
    have hs2 : s-1/2 ≠ 0 := sub_ne_zero.mpr (by intro e; rw [e] at hs; norm_num at hs)
    have hg := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
    have he := System.split_mellin h hs
    rw [Complex.Gamma_add_one s hs0, div_eq_iff (mul_ne_zero hs0 hg)]
    rw [show poles s * S.zeta s * (s * Complex.Gamma s) =
      poles s * s * (Complex.Gamma s * S.zeta s) by ring,he]
    unfold poles
    generalize s-1/2 = b at hs2 ⊢
    field_simp
    ring

theorem System.near_zero (h : S.Expansion P) :
    (System.numerator h).continuation =ᶠ[𝓝 0] fun s =>
      (s * (mellin (S.remainder P) s + P.area / (s-1) + P.rim / (s-1/2)) + P.value) /
        Complex.Gamma (s+1) := by
  filter_upwards [(poles_analytic 0).continuousAt.eventually_ne poles_zero,
    strip_open.mem_nhds strip_zero] with s hp hs
  have ha : s-1 ≠ 0 := left_ne_zero_of_mul hp
  have hb : s-1/2 ≠ 0 := right_ne_zero_of_mul hp
  have hg := gamma_shift_ne hs
  simp only [System.Numerator.continuation,System.numerator,poles]
  generalize s-1/2 = b at hb ⊢
  field_simp
  ring

theorem System.zeta_zero (h : S.Expansion P) :
    (System.numerator h).continuation 0 = P.value := by
  rw [(System.near_zero h).eq_of_nhds]
  simp [Complex.Gamma_one]

end DiskDet.Sobolev.Spectral

