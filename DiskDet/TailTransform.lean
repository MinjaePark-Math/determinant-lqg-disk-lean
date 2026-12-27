import DiskDet.HeatTailFubini

/-! # Mellin transform of the integrated Dirichlet trace -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.tail_transform {s : ℂ} (hs : 1 < s.re) :
    HasMellin S.heatTail s (mellin S.heatC s / s) := by
  have hi := S.tail_fubini hs
  have he : (fun t : ℝ => (t:ℂ)^(s-1) • S.heatTail t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => ∫ v in Ioi (1:ℝ), S.tailProduct s t v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [smul_eq_mul,S.heatTail_scale ht,← integral_const_mul]
    rfl
  refine ⟨hi.integral_prod_left.congr he.symm,?_⟩
  rw [mellin,integral_congr_ae he,integral_integral_swap hi]
  have hsc : (-s-1).re < -1 := by rw [Complex.sub_re,Complex.neg_re,Complex.one_re]; linarith
  calc
    _ = ∫ v in Ioi (1:ℝ), (v:ℂ)^(-s-1) * mellin S.heatC s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have hp : 0 < v := lt_trans zero_lt_one hv
      change mellin (fun t => (v:ℂ)⁻¹ • S.heatC (t*v)) s = (v:ℂ)^(-s-1) * mellin S.heatC s
      rw [mellin_const_smul,mellin_comp_mul_right _ _ hp,smul_eq_mul,smul_eq_mul,
        Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hp.ne'),Complex.cpow_one]
      ring
    _ = _ := by
      rw [integral_mul_const,integral_Ioi_cpow_of_lt hsc zero_lt_one,Complex.ofReal_one,
        Complex.one_cpow,sub_add_cancel]
      ring

end DiskDet.Sobolev.Spectral

