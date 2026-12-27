import DiskDet.AveragedHeat

/-! # Fubini for the path integral of the inserted heat trace -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} {hf : ContDiff ℝ ∞ f} {p : ℝ}

theorem gamma_bound {d : ℝ} (hd : 0 < d) (hp : 2 < p) :
    IntegrableOn (fun t : ℝ => t^(p-2-1) * Real.exp (-(d*t))) (Ioi 0) := by
  by_contra hn
  have h := integral_undef hn
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) hd] at h
  exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hd) _) (Real.Gamma_pos_of_pos
    (sub_pos.mpr hp))).ne' h

theorem weighted_fubini (hm : TraceMeasurable hf) (hp : 2 < p) :
    Integrable (Function.uncurry fun t a : ℝ => (↑(t^(p-1)) : ℂ) * insertedHeat hf a t)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  obtain ⟨C,d,_,hd,h⟩ := uniform_inserted hf
  apply (((gamma_bound hd hp).integrable.const_mul C).comp_fst
    (volume.restrict (Ioc (0:ℝ) 1))).mono'
  · exact (show Measurable (fun z : ℝ × ℝ => (↑(z.1^(p-1)) : ℂ)) by
      fun_prop).aestronglyMeasurable.mul (measurable_trace_product hm)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z ht ha
  have ht' : 0 < z.1 := ht
  simp only [Function.uncurry,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht' _)]
  apply (mul_le_mul_of_nonneg_left (h z.2 ⟨ha.1.le,ha.2⟩ z.1 ht')
    (Real.rpow_pos_of_pos ht' (p-1)).le).trans_eq
  rw [show p-2-1 = p-1-2 by ring,show z.1^(p-1-2) = z.1^(p-1)/z.1^(2:ℝ) from Real.rpow_sub ht' _ _,Real.rpow_two,neg_mul]
  ring

theorem real_mellin (H : ℝ → ℂ) (p : ℝ) :
    mellin H p = ∫ t in Ioi (0 : ℝ), (↑(t^(p-1)) : ℂ) * H t := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [smul_eq_mul,Complex.ofReal_cpow (le_of_lt (show 0 < t from ht)),Complex.ofReal_sub,Complex.ofReal_one]

theorem averaged_mellin (hm : TraceMeasurable hf) (hp : 2 < p) :
    mellin (averagedHeat hf) p = Complex.Gamma p *
      (↑(∫ a in (0 : ℝ)..1, insertion hf p a) : ℂ) := by
  rw [real_mellin]
  simp only [averagedHeat,← integral_const_mul]
  rw [integral_integral_swap (weighted_fubini hm hp)]
  simp_rw [← real_mellin,inserted_mellin hf _ (by linarith : 1 < p)]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal]

end DiskDet.Sobolev.Spectral

