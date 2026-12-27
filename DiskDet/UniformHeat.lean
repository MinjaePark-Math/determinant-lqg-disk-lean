import DiskDet.HeatComparison
import DiskDet.UniformSpectrum

/-! # Uniform inverse-time heat estimates over the whole conformal segment -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

theorem uniform_heat : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t →
    (system (ray hf a)).heat t ≤ C/t := by
  obtain ⟨b,hb,h⟩ := (direction hf).estimate
  obtain ⟨K,hK,hu⟩ := (system (ray hf 0)).heat_upper
  refine ⟨K * Real.exp (2*b),by positivity,fun a ha t ht => ?_⟩
  have hle (z : ℂ) (hz : z ∈ D) : a * f z ≤ 0 * f z + b := by
    rw [zero_mul,zero_add]
    have hfz : ‖f z‖ ≤ b := (h z hz).1
    rw [Real.norm_eq_abs] at hfz
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hfz) ha.1).trans
      (mul_le_of_le_one_left hb ha.2)
  exact ((system (ray hf a)).heat_compare (system (ray hf 0)) (b := b) hle ht).trans
    ((hu _ (div_pos ht (Real.exp_pos _))).trans_eq (by field_simp))

theorem uniform_heat_decay : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      (system (ray hf a)).heat t ≤ C / t * Real.exp (-d*t) := by
  obtain ⟨K,hK,hk⟩ := uniform_heat hf
  obtain ⟨r,hr,hg⟩ := uniform_gap hf
  refine ⟨2*K,r/2,by positivity,by positivity,fun a ha t ht => ?_⟩
  let S := system (ray hf a)
  have he : S.heat t ≤ S.heat (t/2) * Real.exp (-(r/2)*t) := by
    apply hasSum_le _ (S.heat_series ht) ((S.heat_series (half_pos ht)).mul_right _)
    intro i
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (hg a ha i) ht.le]
  exact he.trans (mul_le_mul_of_nonneg_right ((hk a ha _ (half_pos ht)).trans_eq
    (by ring)) (Real.exp_pos _).le)

theorem uniform_inserted_decay : ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ a ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 0 < t →
      ‖insertedHeat hf a t‖ ≤ C / t * Real.exp (-d*t) := by
  obtain ⟨K,d,hK,hd,h⟩ := uniform_heat_decay hf
  refine ⟨‖(direction hf).op‖ * K,d,by positivity,hd,fun a ha t ht => ?_⟩
  exact (inserted_dominated hf a ht).trans
    ((mul_le_mul_of_nonneg_left (h a ha t ht) (norm_nonneg (direction hf).op)).trans_eq (by ring))

end DiskDet.Sobolev.Spectral

