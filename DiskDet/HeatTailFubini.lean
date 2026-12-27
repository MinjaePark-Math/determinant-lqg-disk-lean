import DiskDet.HeatTail

/-! # Absolute integrability of the scaled heat kernel in the Mellin transform -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

def System.tailProduct (s : ℂ) (t v : ℝ) : ℂ :=
  (t:ℂ)^(s-1) * ((v:ℂ)⁻¹ * S.heatC (t*v))

theorem System.tail_fubini {s : ℂ} (hs : 1 < s.re) :
    Integrable (Function.uncurry (S.tailProduct s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 1))) := by
  obtain ⟨C,d,hC,hd,h⟩ := S.heatC_bound
  apply (((gamma_integrable_one hd hs).integrable.const_mul C).mul_prod
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).integrable).mono'
  · rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    intro p hp
    have ht : 0 < p.1 := hp.1
    have hv : 0 < p.2 := lt_trans zero_lt_one hp.2
    have hc := S.heat_continuous.continuousAt (isOpen_Ioi.mem_nhds (mul_pos ht hv))
    apply ContinuousAt.continuousWithinAt
    exact ((Complex.continuousAt_ofReal_cpow_const p.1 (s-1) (Or.inr ht.ne')).comp
      continuousAt_fst).mul
      (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).inv₀
        (Complex.ofReal_ne_zero.mpr hv.ne')).mul
          (hc.comp (f := fun x : ℝ × ℝ => x.1 * x.2) (continuousAt_fst.mul continuousAt_snd)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z ht' hv'
  have ht : 0 < z.1 := ht'
  have hv1 : 1 < z.2 := hv'
  have hv : 0 < z.2 := lt_trans zero_lt_one hv1
  simp only [Function.uncurry,System.tailProduct,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hv,Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.sub_re,Complex.one_re]
  have he : Real.exp (-d*(z.1*z.2)) ≤ Real.exp (-(d*z.1)) := by
    rw [Real.exp_le_exp,neg_mul,← mul_assoc]
    exact neg_le_neg (le_mul_of_one_le_right (mul_pos hd ht).le hv1.le)
  have hle := (h _ (mul_pos ht hv)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hv).le)
    (Real.rpow_pos_of_pos ht (s.re-1)).le).trans_eq
  rw [Real.rpow_sub ht (s.re-1) 1,Real.rpow_one,Real.rpow_neg hv.le,Real.rpow_two]
  ring

end DiskDet.Sobolev.Spectral

