import DiskDet.UniformHeat
import DiskDet.MellinAverage
import DiskDet.TraceMeasurability

/-! # Absolute path integration down to the spectral abscissa -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {f : ℂ → ℝ} {hf : ContDiff ℝ ∞ f} {p : ℝ}

theorem gamma_integrable_one {d : ℝ} (hd : 0 < d) (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => t^(p-1-1) * Real.exp (-(d*t))) (Ioi 0) := by
  by_contra hn
  have h := integral_undef hn
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) hd] at h
  exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hd) _) (Real.Gamma_pos_of_pos
    (sub_pos.mpr hp))).ne' h

theorem full_weighted_fubini (hp : 1 < p) :
    Integrable (Function.uncurry fun t a : ℝ => (↑(t^(p-1)) : ℂ) * insertedHeat hf a t)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  obtain ⟨C,d,_,hd,h⟩ := uniform_inserted_decay hf
  apply (((gamma_integrable_one hd hp).integrable.const_mul C).comp_fst
    (volume.restrict (Ioc (0:ℝ) 1))).mono'
  · exact (show Measurable (fun z : ℝ × ℝ => (↑(z.1^(p-1)) : ℂ)) by
      fun_prop).aestronglyMeasurable.mul (measurable_trace_product (trace_measurable hf))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z ht ha
  have ht' : 0 < z.1 := ht
  simp only [Function.uncurry,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht' _)]
  apply (mul_le_mul_of_nonneg_left (h z.2 ⟨ha.1.le,ha.2⟩ z.1 ht')
    (Real.rpow_pos_of_pos ht' (p-1)).le).trans_eq
  rw [show z.1^(p-1-1) = z.1^(p-1)/z.1^(1:ℝ) from Real.rpow_sub ht' _ _,Real.rpow_one,neg_mul]
  ring

theorem full_averaged_mellin (hp : 1 < p) :
    mellin (averagedHeat hf) p = Complex.Gamma p *
      (↑(∫ a in (0 : ℝ)..1, insertion hf p a) : ℂ) := by
  rw [real_mellin]
  simp only [averagedHeat,← integral_const_mul]
  rw [integral_integral_swap (full_weighted_fubini (hf := hf) hp)]
  simp_rw [← real_mellin,inserted_mellin hf _ (by linarith : 1 < p)]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal]


theorem averaged_small (hf : ContDiff ℝ ∞ f) :
    averagedHeat hf =O[𝓝[>] 0] (fun t : ℝ => t ^ (-1 : ℝ)) := by
  obtain ⟨C,d,hC,hd,h⟩ := uniform_inserted_decay hf
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : 0 < t := ht
  rw [Real.norm_eq_abs,Real.rpow_neg_one,abs_of_pos (inv_pos.mpr he),← div_eq_mul_inv]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun a => insertedHeat hf a t) (s := Ioc (0:ℝ) 1) (by simp)
    (fun a ha => h a ⟨ha.1.le,ha.2⟩ t he)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,mul_one] at hb
  exact hb.trans (mul_le_of_le_one_right (div_nonneg hC he.le)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) he.le)))

theorem averaged_holomorphic (hf : ContDiff ℝ ∞ f) :
    AnalyticOnNhd ℂ (mellin (averagedHeat hf)) {s : ℂ | 1 < s.re} := by
  obtain ⟨d,hd,he⟩ := averaged_decay hf
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  exact (mellin_differentiableAt_of_isBigO_rpow_exp hd
    ((averaged_continuous (trace_measurable hf)).locallyIntegrableOn measurableSet_Ioi) he
    (averaged_small hf) hs).differentiableWithinAt

end DiskDet.Sobolev.Spectral

