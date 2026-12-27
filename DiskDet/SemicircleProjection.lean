import DiskDet.SemicircleGaussian
import DiskDet.SemicircleComparison

/-! # Covariance after projection onto the harmonic component -/
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass HarmonicKernel
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
set_option maxHeartbeats 700000

variable {z w : ℂ} {r s x y : ℝ}

theorem harmonic_le (hz : 0 < z.im) (hw : 0 < w.im) (hne : z ≠ w) :
    K (chart z) (chart w) ≤ kernel correction z w := by
  have diff (u v : ℂ) : ‖1-u*conj v‖^2 - ‖u-v‖^2 = (1-‖u‖^2)*(1-‖v‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have hn (u : ℂ) (hu : 0 < u.im) : 0 ≤ 1 - ‖chart u‖^2 := by
    nlinarith [chart_lt hu,norm_nonneg (chart u)]
  have he := mul_nonneg (hn z hz) (hn w hw)
  rw [← diff] at he
  have hh := le_of_sq_le_sq (sub_nonneg.mp he) (norm_nonneg _)
  have hne' : chart z ≠ chart w := by
    intro h
    exact hne (by rw [← inverse_chart hz.le,h,inverse_chart hw.le])
  rw [disk_covariance hz hw hne,K]
  linarith only [log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne')) hh]

theorem arc_avoids (y : ℝ) (hs : 0 < s) (z : ℂ) :
    ∀ᵐ θ ∂volume.restrict (Ioo 0 π), z ≠ circleMap y s θ := by
  by_cases h : ∃ a ∈ Ioo (0:ℝ) π, z = circleMap y s a
  · obtain ⟨a,ha,rfl⟩ := h
    have hinj := injOn_circleMap_of_abs_sub_le' (c := (y:ℂ)) (a := 0) (b := π)
      hs.ne' (by linarith [pi_pos])
    have hne : ∀ᵐ θ : ℝ, θ ≠ a := by rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hne] with θ hθ hn
    exact fun he => hn (hinj ⟨hθ.1.le,hθ.2⟩ ⟨ha.1.le,ha.2⟩ he.symm)
  · exact (ae_restrict_mem measurableSet_Ioo).mono (fun θ hθ he => h ⟨θ,hθ,he⟩)

def test (v : H) (z : ℂ) := ⟪v,pointL2 (chart z)⟫_ℝ

theorem good_test (v : H) (x : ℝ) (hr : 0 < r) : Good x r (test v) := by
  rw [Good,intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  unfold IntegrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact (innerSL ℝ v).integrable_comp (arcVector_integrable x hr)

theorem test_avg (v : H) (x : ℝ) (hr : 0 < r) :
    avg x r (test v) = ⟪v,meanVector x r⟫_ℝ := by
  rw [meanVector,real_inner_smul_right,avg,intervalIntegral.integral_of_le pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  exact congrArg (fun a : ℝ => π⁻¹ * a) ((innerSL ℝ v).integral_comp_comm
    (arcVector_integrable x hr))

theorem test_upper (hz : 0 < z.im) (y : ℝ) (hs : 0 < s) :
    ⟪pointL2 (chart z),meanVector y s⟫_ℝ ≤ avg y s (kernel correction z) := by
  rw [← test_avg _ y hs]
  have hk : Good y s (kernel correction z) :=
    ((good_singular y s z).add (good_const y s _)).add (good_cont correction_cont y s)
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le]
  apply integral_mono_ae (good_test _ _ hs).1 hk.1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,arc_avoids y hs z] with θ hθ hn
  have hi := arch_pos y hs hθ
  rw [test,pointL2_inner (chart_lt hz) (chart_lt hi)]
  exact harmonic_le hz hi hn

def harmonicPair (r s : ℝ) (p : ℝ × ℝ) := ⟪meanVector p.1 r,meanVector p.2 s⟫_ℝ

theorem harmonic_upper (x y : ℝ) (hr : 0 < r) (hs : 0 < s) :
    harmonicPair r s (x,y) ≤ paired correction x r y s := by
  have hk : Good x r (fun z => avg y s (kernel correction z)) := by
    simp_rw [first_avg correction_cont y hs]
    exact (((good_trunc x r y hs).mul _).add (good_cont correction_cont x r)).add (good_const x r _)
  change ⟪meanVector x r,meanVector y s⟫_ℝ ≤ _
  rw [real_inner_comm,← test_avg _ x hr]
  apply avg_compare (good_test _ _ hr) hk
  intro θ hθ
  rw [test,real_inner_comm]
  exact test_upper (arch_pos x hr hθ) y hs

theorem mean_norm (x : ℝ) (hr : 0 < r) :
    ‖meanVector x r‖^2 ≤ -2 * log r + 2 * avg x r correction := by
  have h := harmonic_upper x x hr hr
  rw [harmonicPair,real_inner_self_eq_norm_sq,paired_same correction_cont x hr hr,max_self] at h
  simpa only [two_mul,add_assoc] using h

end DiskDet.Semicircle
end
