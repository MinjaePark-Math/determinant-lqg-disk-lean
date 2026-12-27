import DiskDet.RelativeHeat

/-! # Controlling the cutoff error by ordinary heat traces -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real

/-- The constant terms cancel for the difference of two disk traces. -/
def heatTerms (f : ℂ → ℝ) (t : ℝ) : ℝ :=
  areaChange f / (4*π*t) - rimChange f / (8*Real.sqrt π*Real.sqrt t)

def heatDefect {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) : ℂ :=
  (system hf).heatC t - (system flat).heatC t - (heatTerms f t : ℂ)

theorem cutoffTerms_deriv (f : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => cutoffTerms f (x^2)) (-2/r * heatTerms f (r^2)) r := by
  let g (x : ℝ) := areaChange f / (4*π*x^2) - rimChange f / (4*Real.sqrt π*x)
    + dirichlet f / 6 + boundaryMean f / 3 + fluxMean f / 2
  have hA := (hasDerivAt_const r (areaChange f)).div
    (((hasDerivAt_id' r).pow 2).const_mul (4*π)) (by dsimp; positivity)
  have hL := (hasDerivAt_const r (rimChange f)).div
    ((hasDerivAt_id' r).const_mul (4*Real.sqrt π)) (by dsimp; positivity)
  have h : HasDerivAt g (-2/r * heatTerms f (r^2)) r := by
    convert ((((hA.sub hL).add_const (dirichlet f / 6)).add_const
      (boundaryMean f / 3)).add_const (fluxMean f / 2)) using 1
    rw [heatTerms,Real.sqrt_sq hr.le]
    simp only [Pi.pow_apply]
    field_simp
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  rw [cutoffTerms,Real.sqrt_sq (le_of_lt hx)]

theorem cutoffError_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => cutoffError hf (x^2))
      ((-2 : ℂ)/r * heatDefect hf (r^2)) r := by
  have h := (((system hf).heatTail_derivative (pow_pos hr 2)).sub
    ((system flat).heatTail_derivative (pow_pos hr 2))).scomp
      (h := fun x : ℝ => x^2) r ((hasDerivAt_id' r).pow 2)
  convert h.sub (cutoffTerms_deriv f hr).ofReal_comp using 1
  simp only [heatDefect,Complex.real_smul]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

end DiskDet.Sobolev.Spectral

