import DiskDet.IntegrateSupport
import DiskDet.RayVariation

/-! # Integrated variation of the spectral zeta function on its half-plane of convergence -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ}

theorem insertion_monotone (hp : 1 < p) : Monotone (insertion hf p) := by
  have h : Supports (Z hf p) (fun a => 2*p*insertion hf p a) := supports hf hp
  intro a b hab
  exact le_of_mul_le_mul_left (h.monotone hab) (by linarith : 0 < 2*p)

theorem insertion_integrable (hp : 1 < p) :
    IntervalIntegrable (insertion hf p) volume 0 1 := (insertion_monotone hf hp).intervalIntegrable

theorem integrated (hp : 1 < p) :
    Z hf p 1 - Z hf p 0 = 2*p * ∫ a in (0:ℝ)..1, insertion hf p a := by
  have h : Supports (Z hf p) (fun a => 2*p*insertion hf p a) := supports hf hp
  exact h.integrate.trans (intervalIntegral.integral_const_mul _ _)

theorem ray_zeta (a p : ℝ) : zeta (ray hf a) p = (Z hf p a : ℂ) := by
  unfold zeta System.zeta Z
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [Complex.ofReal_cpow ((system (ray hf a)).pos i).le,Complex.ofReal_neg]

theorem zeta_congr {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (e : f = g) : zeta hf = zeta hg := by
  subst g
  rfl

theorem zeta_variation (hp : 1 < p) :
    zeta hf p - zeta (contDiff_const (c := (0:ℝ)) : ContDiff ℝ ∞ (fun _ : ℂ => (0:ℝ))) p =
      (↑(2*p * ∫ a in (0:ℝ)..1, insertion hf p a) : ℂ) := by
  have h₁ := zeta_congr hf (ray hf 1) (by ext z; simp)
  have h₀ := zeta_congr (f := fun _ : ℂ => (0:ℝ)) contDiff_const (ray hf 0) (by ext z; simp)
  rw [h₁,h₀,ray_zeta hf 1,ray_zeta hf 0,← Complex.ofReal_sub,integrated hf hp]

end DiskDet.Sobolev.Spectral

