import DiskDet.SemicircleZoom
import DiskDet.SemicircleProjection

/-! # The exact scale dependence of the diagonal variance

The logarithmic divergence and the average log Jacobian are explicit.
The remaining finite constant is independent of the point and the scale.
-/
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle
open Sobolev HarmonicMass HarmonicKernel
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {z w : ℂ} (x : ℝ) {r : ℝ}

theorem reflected_ne (hz : 0 < z.im) (hw : 0 < w.im) : conj w - z ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [Complex.sub_im,Complex.conj_im,Complex.zero_im] at he
  linarith

theorem cayley_harmonic (hz : 0 < z.im) (hw : 0 < w.im) :
    K (chart z) (chart w) = -2 * log ‖conj w - z‖ + correction z + correction w := by
  by_cases he : z = w
  · subst w
    have h : conj z - z = -((2*z.im:ℝ):ℂ) * Complex.I := by
      apply Complex.ext <;> simp
      ring
    rw [chart_diag hz,h,norm_mul,norm_neg,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*z.im)]
    ring
  have h := disk_covariance hz hw he
  rw [kernel,singular,chart_log hz.le hw.le he,norm_sub_rev w z] at h
  rw [K]
  linarith only [h,correction_eq hz.le,correction_eq hw.le]

theorem loc_pos (hr : 0 < r) (hz : 0 < z.im) : 0 < (loc x r z).im := by
  rw [loc_im]
  exact mul_pos hr hz

theorem harmonic_zoom (hr : 0 < r) (hz : 0 < z.im) (hw : 0 < w.im) :
    K (window x r z) (window x r w) + correction w =
      K (chart z) (chart w) + correction (loc x r w) +
        (correction (loc x r z) - correction z - 2 * log r) := by
  have h : conj (loc x r w) - loc x r z = (r : ℂ) * (conj w - z) := by
    simp only [loc,map_add,map_mul,Complex.conj_ofReal]
    ring
  rw [window,window,cayley_harmonic (loc_pos x hr hz) (loc_pos x hr hw),
    cayley_harmonic hz hw,h,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,log_mul hr.ne' (norm_ne_zero_iff.mpr (reflected_ne hz hw))]
  ring

theorem unit_loc (r t : ℝ) : loc x r (circleMap 0 1 t) = circleMap x r t := by
  simp [circleMap,loc]

theorem avg_loc (r : ℝ) (f : ℂ → ℝ) :
    avg 0 1 (f ∘ loc x r) = avg x r f := by
  simp only [avg,Function.comp_def,Complex.ofReal_zero,unit_loc]

theorem good_loc {f : ℂ → ℝ} (hf : Good x r f) : Good 0 1 (f ∘ loc x r) := by
  simpa only [Good,Function.comp_def,Complex.ofReal_zero,unit_loc] using hf

theorem transport_avg {f g : ℂ → ℝ} {b : ℝ}
    (hf : Good x r f) (hg : Good 0 1 g)
    (h : ∀ z : ℂ, 0 < z.im → f (loc x r z) + correction z =
      g z + correction (loc x r z) + b) :
    avg x r f + avg 0 1 correction = avg 0 1 g + avg x r correction + b := by
  have h₁ := (good_loc x hf).add (good_cont correction_cont 0 1)
  have h₂ := (hg.add (good_loc x (good_cont correction_cont x r))).add (good_const 0 1 b)
  have he (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) π) := h _ (arch_pos 0 one_pos hθ)
  have heq := le_antisymm (avg_compare h₁ h₂ fun θ ht => (he θ ht).le)
    (avg_compare h₂ h₁ fun θ ht => (he θ ht).ge)
  rw [avg_add (good_loc x hf) (good_cont correction_cont 0 1),
    avg_add (hg.add (good_loc x (good_cont correction_cont x r))) (good_const 0 1 b),
    avg_add hg (good_loc x (good_cont correction_cont x r)),avg_loc,avg_loc,avg_const] at heq
  exact heq

theorem point_zoom (hr : 0 < r) (hz : 0 < z.im) :
    ⟪pointL2 (window x r z),meanVector x r⟫_ℝ + correction z =
    ⟪pointL2 (chart z),meanVector 0 1⟫_ℝ + correction (loc x r z) +
      (avg x r correction - avg 0 1 correction - 2 * log r) := by
  have h := transport_avg x (b := correction (loc x r z) - correction z - 2 * log r)
    (good_test (pointL2 (window x r z)) x hr) (good_test (pointL2 (chart z)) 0 one_pos)
    (by
      intro w hw
      unfold test window
      rw [pointL2_inner (chart_lt (loc_pos x hr hz)) (chart_lt (loc_pos x hr hw)),
        pointL2_inner (chart_lt hz) (chart_lt hw)]
      exact harmonic_zoom x hr hz hw)
  rw [test_avg _ x hr,test_avg _ 0 one_pos] at h
  linarith only [h]

theorem harmonic_variance (hr : 0 < r) :
    ‖meanVector x r‖^2 = ‖meanVector 0 1‖^2 +
      2 * (avg x r correction - avg 0 1 correction) - 2 * log r := by
  have h := transport_avg x (b := avg x r correction - avg 0 1 correction - 2 * log r)
    (good_test (meanVector x r) x hr) (good_test (meanVector 0 1) 0 one_pos)
    (by
      intro z hz
      unfold test
      rw [real_inner_comm _ (meanVector x r),real_inner_comm _ (meanVector 0 1)]
      exact point_zoom x hr hz)
  rw [test_avg _ x hr,test_avg _ 0 one_pos,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  linarith only [h]

def varianceOffset := fullVariance 0 one_pos - 2 * avg 0 1 correction

theorem full_variance_formula (hr : 0 < r) :
    fullVariance x hr = varianceOffset - 2 * log r + 2 * avg x r correction := by
  unfold varianceOffset fullVariance
  rw [dirichlet_variance x hr,harmonic_variance x hr]
  ring

end DiskDet.Semicircle
end
