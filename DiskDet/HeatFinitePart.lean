import DiskDet.SquareRootRate

/-! # Finite part and rate from a relative estimate on the ordinary traces -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

/-- The difference of ordinary heat traces with the geometric area and
boundary terms subtracted. This hypothesis contains no determinant. -/
def TraceRate (hf : ContDiff ℝ ∞ f) : Prop :=
  heatDefect hf =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2:ℝ))

theorem cutoffError_real (t : ℝ) : ((cutoffError hf t).re : ℂ) = cutoffError hf t := by
  have h {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ) :
      S.heatTail t = ↑(∫ u in Ioi t, u⁻¹ * S.heat u) := by
    rw [← integral_complex_ofReal,System.heatTail]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,System.heatC]
  simp only [cutoffError,h,← Complex.ofReal_sub,Complex.ofReal_re]

theorem cutoff_rate (h : TraceRate hf) :
    ∃ c : ℝ, Tendsto (cutoffError hf) (𝓝[>] 0) (𝓝 (c:ℂ)) ∧
      (fun t => cutoffError hf t - (c:ℂ)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2:ℝ)) := by
  obtain ⟨K,hK⟩ := isBigO_iff.mp h
  have hp : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos (show 0 < x from hx) 2
  have hb : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖(-2 : ℂ)/x * heatDefect hf (x^2)‖ ≤ 2*|K|+1 := by
    filter_upwards [self_mem_nhdsWithin,hp.eventually hK] with x hx h'
    have hx' : 0 < x := hx
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq hx'.le,Real.norm_eq_abs,abs_of_pos hx'] at h'
    rw [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 2/x)).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hx'.le,le_abs_self K]
  obtain ⟨c,hl,he⟩ := square_time_limit (cutoffError hf)
    (fun x => (-2 : ℂ)/x * heatDefect hf (x^2)) (fun _ hx => cutoffError_deriv hf hx)
    (by positivity : (0:ℝ) < 2*|K|+1) hb
  have hr : (c.re:ℂ) = c := by
    have ht := (Complex.continuous_ofReal.tendsto c.re).comp ((Complex.continuous_re.tendsto c).comp hl)
    exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall (cutoffError_real hf))) hl
  exact ⟨c.re,by rw [hr]; exact hl,by rw [hr]; exact he⟩

end DiskDet.Sobolev.Spectral

