import Mathlib.Analysis.MellinInversion

/-! # Uniqueness on a vertical line by inversion of the zero transform -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

theorem mellin_vertical_zero {G : ℝ → ℂ} {p t : ℝ} (ht : 0 < t)
    (hi : MellinConvergent G p) (hc : ContinuousAt G t)
    (hz : ∀ s : ℂ, s.re = p → mellin G s = 0) : G t = 0 := by
  have h (y : ℝ) : mellin G ((p:ℂ) + y * Complex.I) = 0 :=
    hz _ (by simp)
  have hv : Complex.VerticalIntegrable (mellin G) p := by
    simp only [Complex.VerticalIntegrable,h]
    exact integrable_zero _ _ _
  rw [← mellin_inversion p G ht hi hv hc]
  simp [mellinInv,h]

theorem mellin_vertical_eq {F G : ℝ → ℂ} {p t : ℝ} (ht : 0 < t)
    (hf : ContinuousAt F t) (hg : ContinuousAt G t)
    (hi : ∀ s : ℂ, s.re = p → ∃ y, HasMellin F s y ∧ HasMellin G s y) :
    F t = G t := by
  obtain ⟨_,h₁,h₂⟩ := hi p rfl
  apply sub_eq_zero.mp
  apply mellin_vertical_zero ht (hasMellin_sub h₁.1 h₂.1).1 (hf.sub hg)
  intro s hs
  obtain ⟨_,a,b⟩ := hi s hs
  rw [(hasMellin_sub a.1 b.1).2,a.2,b.2,sub_self]

end DiskDet.Sobolev.Spectral

