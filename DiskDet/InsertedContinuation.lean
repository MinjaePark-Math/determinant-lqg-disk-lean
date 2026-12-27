import DiskDet.AveragedRemainder

/-! # Analytic continuation of the integrated insertion and its value at zero -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} {hf : ContDiff ℝ ∞ f} {P : Coeff}

def insertNumerator (hf : ContDiff ℝ ∞ f) (P : Coeff) (s : ℂ) : ℂ :=
  (poles s * (s * mellin (weightedRemainder hf P) s + P.value) +
    s * ((s-1/2) * P.area + (s-1) * P.rim)) / Complex.Gamma (s+1)

theorem insert_regular (h : WeightedExpansion hf P) :
    AnalyticOnNhd ℂ (insertNumerator hf P) strip := by
  intro z hz
  have hi : AnalyticAt ℂ (fun s => s) z := analyticAt_id
  exact ((poles_analytic z |>.mul ((hi.mul (weighted_analytic h z hz)).add
    analyticAt_const)).add (hi.mul (((hi.sub analyticAt_const).mul analyticAt_const).add
    ((hi.sub analyticAt_const).mul analyticAt_const)))).div
      (gamma_shift z hz) (gamma_shift_ne hz)

theorem insert_agrees (h : WeightedExpansion hf P) {p : ℝ} (hp : 2 < p) :
    insertNumerator hf P p = poles p * J hf p := by
  have he := weighted_split h hp
  have hs : 1 < (p:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hs0 : (p:ℂ) ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  have hs1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by intro e; simp [e] at hs)
  have hs2 : (p:ℂ)-1/2 ≠ 0 := sub_ne_zero.mpr (by intro e; rw [e] at hs; norm_num at hs)
  have hg := Complex.Gamma_ne_zero_of_re_pos (show 0 < (p:ℂ).re by linarith)
  rw [insertNumerator,Complex.Gamma_add_one _ hs0,div_eq_iff (mul_ne_zero hs0 hg)]
  rw [show poles p * J hf p * ((p:ℂ) * Complex.Gamma p) =
    poles p * p * (Complex.Gamma p * J hf p) by ring,he]
  unfold poles
  generalize (p:ℂ)-1/2 = b at hs2 ⊢
  field_simp
  ring

theorem insert_at_zero : insertNumerator hf P 0 / poles 0 = P.value := by
  simp only [insertNumerator,zero_mul,zero_add,add_zero,Complex.Gamma_one,div_one]
  exact mul_div_cancel_left₀ _ poles_zero

theorem variation_on_ray (h : WeightedExpansion hf P) {p : ℝ} (hp : 2 < p) :
    zeta hf p - zeta (contDiff_const (c := (0:ℝ)) : ContDiff ℝ ∞ (fun _ : ℂ => (0:ℝ))) p =
      2*(p:ℂ) * (insertNumerator hf P p / poles p) := by
  have hn : poles p ≠ 0 := by
    have hs : 1 < (p:ℂ).re := by rw [Complex.ofReal_re]; linarith
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (by intro hh; rw [hh,Complex.one_re] at hs; linarith)
    · exact sub_ne_zero.mpr (by intro hh; rw [hh] at hs; norm_num at hs)
  rw [insert_agrees h hp,mul_div_cancel_left₀ _ hn,zeta_variation hf (by linarith : 1 < p),J]
  push_cast
  rfl

end DiskDet.Sobolev.Spectral

