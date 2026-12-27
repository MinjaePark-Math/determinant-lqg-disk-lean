import DiskDet.FullMellin

/-! # Dirichlet heat trace integrated above a positive cutoff -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

def System.heatTail (t : ℝ) : ℂ :=
  ∫ u in Ioi t, (u:ℂ)⁻¹ * S.heatC u

theorem System.heatTail_scale {t : ℝ} (ht : 0 < t) :
    S.heatTail t = ∫ v in Ioi (1:ℝ), (v:ℂ)⁻¹ * S.heatC (t*v) := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => (u:ℂ)⁻¹ * S.heatC u) 1 ht
  rw [mul_one,← System.heatTail] at h
  rw [← smul_inv_smul₀ ht.ne' (S.heatTail t),← h,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  dsimp only
  rw [Complex.real_smul,Complex.ofReal_mul,mul_inv_rev,← mul_assoc,← mul_assoc,mul_comm (t : ℂ)
    (v:ℂ)⁻¹,mul_assoc (v:ℂ)⁻¹,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),mul_one]

theorem System.heatC_bound :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ t : ℝ, 0 < t →
      ‖S.heatC t‖ ≤ C/t * Real.exp (-d*t) := by
  obtain ⟨K,hK,hk⟩ := S.heat_upper
  obtain ⟨r,hr,hg⟩ := S.gap
  refine ⟨2*K,r/2,by positivity,by positivity,fun t ht => ?_⟩
  rw [System.heatC,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((S.heat_series ht).nonneg fun _ => (Real.exp_pos _).le)]
  have he : S.heat t ≤ S.heat (t/2) * Real.exp (-(r/2)*t) := by
    apply hasSum_le _ (S.heat_series ht) ((S.heat_series (half_pos ht)).mul_right _)
    intro i
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right (hg i) ht.le]
  exact he.trans (mul_le_mul_of_nonneg_right ((hk _ (half_pos ht)).trans_eq
    (by ring)) (Real.exp_pos _).le)

theorem System.heatTail_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => (u:ℂ)⁻¹ * S.heatC u) (Ioi t) := by
  obtain ⟨K,_,h⟩ := S.heat_upper
  have hc : ContinuousOn (fun u : ℝ => (u:ℂ)⁻¹ * S.heatC u) (Ioi t) :=
    (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu =>
      Complex.ofReal_ne_zero.mpr (ht.trans hu).ne').mul
        (S.heat_continuous.mono (Ioi_subset_Ioi ht.le))
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ht).integrable.const_mul K).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := ht.trans hu
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu',
    System.heatC,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((S.heat_series hu').nonneg fun _ => (Real.exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_left (h u hu') (inv_pos.mpr hu').le).trans_eq
  rw [Real.rpow_neg hu'.le,Real.rpow_two]
  ring

theorem System.heatTail_continuous {t : ℝ} (ht : 0 < t) :
    ContinuousAt S.heatTail t := by
  have hi := S.heatTail_integrable (half_pos ht)
  have he : S.heatTail =ᶠ[𝓝 t] fun x =>
      ∫ u in Ioi (t/2), (Ioi x).indicator (fun v : ℝ => (v:ℂ)⁻¹ * S.heatC v) u := by
    filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with x hx
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
      (Ioi_subset_Ioi (le_of_lt hx))]
    rfl
  apply ContinuousAt.congr _ he.symm
  refine continuousAt_of_dominated (bound := fun u : ℝ => ‖(u:ℂ)⁻¹ * S.heatC u‖)
    (Eventually.of_forall fun x => (hi.integrable.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun u => ?_) hi.integrable.norm ?_
  · exact norm_indicator_le_norm_self _ _
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t from
    by simp [ae_iff])] with u hu
  rcases lt_or_gt_of_ne hu with h|h
  · apply continuousAt_const.congr (f := fun _ => (0:ℂ))
    filter_upwards [Ioi_mem_nhds h] with x hx
    rw [indicator_of_notMem (show u ∉ Ioi x from not_lt.mpr (show u ≤ x from le_of_lt hx))]
  · apply continuousAt_const.congr (f := fun _ => (u:ℂ)⁻¹ * S.heatC u)
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [indicator_of_mem (show u ∈ Ioi x from hx)]

end DiskDet.Sobolev.Spectral

