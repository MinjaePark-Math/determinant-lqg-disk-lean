import DiskDet.SemicirclePinContinuity

/-! # The remaining Dirichlet potential has zero boundary data
Use the logarithmic semicircle integral to compute the boundary values
of the harmonic contribution, including at the pole. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open HarmonicKernel Real Metric
open scoped ComplexConjugate

def linearLog (z w : ℂ) := log ‖Complex.I * (1+z) - (1-z)*w‖

theorem linearLog_avg {z : ℂ} (hz : ‖z‖ = 1) :
    Good 0 1 (linearLog z) ∧ avg 0 1 (linearLog z) = log (max ‖1-z‖ ‖1+z‖) := by
  by_cases h : z = 1
  · subst z
    have he : linearLog 1 = fun _ => log ‖(1:ℂ)+1‖ := by
      funext w
      simp [linearLog]
    rw [he,avg_const,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    exact ⟨good_const _ _ _,rfl⟩
  let y := (CayleyKernel.f z).re
  have hy : (y:ℂ) = CayleyKernel.f z := by
    apply Complex.ext
    · rfl
    · simp [CayleyKernel.f,MobiusChart.cayley_im,Complex.normSq_eq_norm_sq,hz]
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hn := norm_pos_iff.mpr hd
  have he (w : ℂ) (hw : (y:ℂ) ≠ w) :
      linearLog z w = log ‖1-z‖ + log ‖(y:ℂ)-w‖ := by
    have hh : (1-z)*((y:ℂ)-w) = Complex.I * (1+z) - (1-z)*w := by
      rw [hy,CayleyKernel.f,MobiusChart.cayley]
      field_simp
    rw [linearLog,← hh,norm_mul,log_mul hn.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))]
  have hg : Good 0 1 (fun w => log ‖(y:ℂ)-w‖) := by
    simp_rw [norm_sub_rev (y:ℂ)]
    exact half_good (circleIntegrable_log_norm_sub_const _)
  let F := fun w : ℂ => log ‖1-z‖ + log ‖(y:ℂ)-w‖
  have hf := (good_const 0 1 (log ‖1-z‖)).add hg
  have ha : (fun θ => linearLog z (circleMap ((0:ℝ):ℂ) 1 θ)) =ᵐ[volume.restrict (Ioo 0 π)]
      (fun θ => F (circleMap ((0:ℝ):ℂ) 1 θ)) := (arc_avoids 0 one_pos y).mono fun _ hw => he _ hw
  have hgood : Good 0 1 (linearLog z) := by
    rw [Good,intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le,IntegrableOn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ((hf.1.mono_set Ioo_subset_Ioc_self).integrable).congr ha.symm
  have heq : avg 0 1 (linearLog z) = avg 0 1 F := by
    rw [avg,avg,intervalIntegral.integral_of_le pi_pos.le,intervalIntegral.integral_of_le pi_pos.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,integral_congr_ae ha]
  rw [heq]
  unfold F
  rw [avg_add (good_const _ _ _) hg,avg_const,real_log_avg _ _ one_pos]
  have hy' : |y| = ‖1+z‖ / ‖1-z‖ := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,hy,CayleyKernel.f,MobiusChart.cayley,
      norm_mul,Complex.norm_I,one_mul,norm_div]
  refine ⟨hgood,?_⟩
  rw [zero_sub,abs_neg,hy',← log_mul hn.ne' (by positivity),mul_max_of_nonneg _ _ hn.le,
    mul_one,mul_div_cancel₀ _ hn.ne']

theorem boundary_reflection {z : ℂ} (hz : ‖z‖ = 1) (w : ℂ) :
    ‖1-z*conj w‖ = ‖z-w‖ := by
  have hh : z * conj z = 1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  calc
    _ = ‖z * conj (z-w)‖ := by rw [map_sub,mul_sub,hh]
    _ = _ := by rw [norm_mul,Complex.norm_conj,hz,one_mul]

theorem pinK_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    pinK 0 1 z = CayleyKernel.offset z + avg 0 1 correction := by
  obtain ⟨hg,he⟩ := linearLog_avg hz
  have ht : pinK 0 1 z = avg 0 1 (fun w => correction w + log 2 - 2 * linearLog z w) := by
    apply arc_congr_open
    intro θ hθ
    let w := circleMap ((0:ℝ):ℂ) 1 θ
    have hw : 0 < w.im := arch_pos 0 one_pos hθ
    have hn := den hw.le
    have hd : z - chart w ≠ 0 := sub_ne_zero.mpr fun e =>
      (chart_lt hw).ne (e ▸ hz)
    have hm : Complex.I * (1+z) - (1-z)*w = (z - chart w)*(w+Complex.I) := by
      unfold chart
      field_simp
      ring
    change K z (chart w) = correction w + log 2 - 2 * linearLog z w
    rw [K,boundary_reflection hz,correction_eq hw.le,linearLog,hm,norm_mul,
      log_mul (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr hn)]
    ring
  have hc := good_cont correction_cont 0 1
  rw [ht,avg_sub_good (hc.add (good_const _ _ _)) (hg.mul 2),avg_add hc (good_const _ _ _),
    avg_const,avg_mul,he,CayleyKernel.offset]
  ring

theorem pinD_boundary {z : ℂ} (hz : ‖z‖ = 1) : pinD z = 0 := by
  have h : zeroGreen z = fun _ => 0 := by
    funext w
    rw [zeroGreen,boundary_reflection hz,sub_self]
  simp [pinD,h,Function.comp_def]

theorem pinD_closed : ContinuousOn pinD (closedBall 0 1) := by
  refine ((offset_continuous.continuousOn.add
    (continuousOn_const (c := avg 0 1 correction))).sub (pinK_closed 0 one_pos)).congr ?_
  intro z hz
  rcases (mem_closedBall_zero_iff.mp hz).eq_or_lt with he|hl
  · simp only [pinD_boundary he,pinK_boundary he,sub_self]
  exact pinD_eq hl


end DiskDet.Semicircle
end
