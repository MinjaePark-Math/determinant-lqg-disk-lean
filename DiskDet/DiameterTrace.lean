import DiskDet.DiameterStrip

/-! The completed trace is the literal average whenever the zero extension
has a continuous representative. No regularity of a generic energy vector is used. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


theorem error_bound {b : ℝ} (hb : 0 < b) : ‖errorVec b‖ ^ 2 ≤ 32*b := by
  have hn : ‖errorVec b‖ ^ 2 = ∫ z in strip b, ‖vecFn b z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator (ms b)]
    apply integral_congr_ae
    filter_upwards [(strip_mem b (cv b)).coeFn_toLp] with z hz
    change errorVec b z = _ at hz
    rw [real_inner_self_eq_norm_sq,hz]
    by_cases he : z ∈ strip b <;> simp [he]
  have hc : IsCompact (strip b) :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc
  have h : (∫ z in strip b, ‖vecFn b z‖ ^ 2) ≤ ∫ _ in strip b, (16:ℝ) := by
    refine setIntegral_mono_on (((cv b).norm.pow 2).continuousOn.integrableOn_compact hc)
      (integrableOn_const hc.measure_lt_top.ne) (ms b) ?_
    intro z hz
    have hx : 0 ≤ z.re := hz.1.1
    have hy : z.re ≤ b := hz.2.1
    have hr : |ramp b z.re| ≤ 1 := by
      rw [ramp,abs_le]
      constructor
      · linarith [mul_nonneg (inv_nonneg.mpr hb.le) hx]
      · linarith [mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hb.le),inv_mul_cancel₀ hb.ne']
    have hw : |w z.im| ≤ 4 := by
      rw [w,abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg z.im]
    have hu : ‖vecFn b z‖ ≤ 4 := by
      rw [vecFn,norm_smul,field,norm_smul,norm_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hw
    nlinarith [norm_nonneg (vecFn b z)]
  rw [hn]
  refine h.trans_eq ?_
  rw [setIntegral_const,Measure.real,strip,box,volume_preserving_equiv_real_prod.measure_preimage
    measurableSet_Icc.nullMeasurableSet,Icc_prod_eq,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by simpa using hb.le),
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  norm_num
  ring

theorem error_zero : Tendsto errorVec (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun b => ‖errorVec b‖^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' : Tendsto (fun b : ℝ => 32*b) (𝓝[>] (0:ℝ)) (𝓝 (32*0)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    rw [mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (.of_forall fun _ => sq_nonneg _) (Eventually.mono self_mem_nhdsWithin fun _ hb => error_bound hb)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

open Sobolev

theorem strip_all {b : ℝ} (hb : 0 < b) (u : H0) :
    (2 * Real.pi)⁻¹ * (⟪area b, toL2 u⟫_ℝ + ⟪errorVec b, factor⁻¹ • u.val⟫_ℝ) =
      ⟪traceVector 0 one_pos, u⟫_ℝ := by
  have H : (fun x : H0 => (2 * Real.pi)⁻¹ *
      (⟪area b, toL2 x⟫_ℝ + ⟪errorVec b, factor⁻¹ • x.val⟫_ℝ)) =
      fun x => ⟪traceVector 0 one_pos, x⟫_ℝ := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    have hv : factor⁻¹ • (into t).val = gradients t :=
      inv_smul_smul₀ factor_pos.ne' (gradients t)
    simp only [Function.comp_apply,toL2_into,hv,strip_test hb,trace_test,trace]
  exact congrFun H u

def slice (f : ℂ → ℝ) (x : ℝ) := ∫ y : ℝ in -1..1, w y * f (plane (x,y))

theorem area_limit {u : Plain} {f : ℂ → ℝ} (hf : Continuous f)
    (he : (u : ℂ → ℝ) =ᵐ[volume] f) :
    Tendsto (fun b => ⟪area b, u⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 (slice f 0)) := by
  have hc : Continuous (slice f) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x y => w y * f (plane (x,y))) ((cw.comp continuous_snd).mul
        (hf.comp plane.continuous)) continuous_const
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (h.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hp : 0 < b := hb
  let g := fun p : ℝ × ℝ => b⁻¹ * w p.2 * f (plane p)
  have hg : Continuous g := (continuous_const.mul (cw.comp continuous_snd)).mul (hf.comp plane.continuous)
  rw [zero_add,intervalIntegral.integral_same,sub_zero,smul_eq_mul, area_test b _ he,box,
    Measure.volume_eq_prod,Icc_prod_eq,setIntegral_prod g
      (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le hp.le, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [slice,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc, ← integral_const_mul, g, mul_assoc]

theorem trace_continuous_rep {u : H0} {f : ℂ → ℝ} (hf : Continuous f)
    (he : (toL2 u : ℂ → ℝ) =ᵐ[volume] f) :
    ⟪traceVector 0 one_pos,u⟫_ℝ = avg 0 1 (f ∘ chart) := by
  rw [← trace_eq hf.continuousOn]
  have hh := error_zero.inner (𝕜 := ℝ) (tendsto_const_nhds (x := factor⁻¹ • u.val))
  rw [inner_zero_left] at hh
  have ha := (area_limit hf he).add hh
  rw [add_zero] at ha
  refine tendsto_nhds_unique ?_ (ha.const_mul ((2 * Real.pi)⁻¹))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (strip_all hb u).symm

end DiskDet.DiameterGreen
