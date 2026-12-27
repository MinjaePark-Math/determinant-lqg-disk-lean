import DiskDet.UniformSpectrum

/-! # Averaging the inserted trace over the conformal path -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

def averagedHeat (t : ℝ) : ℂ := ∫ a in Ioc (0:ℝ) 1, insertedHeat hf a t

def TraceMeasurable : Prop :=
  ∀ t : ℝ, 0 < t → Measurable fun a => insertedHeat hf a t

theorem averaged_decay : ∃ d : ℝ, 0 < d ∧
    averagedHeat hf =O[atTop] (fun t => Real.exp (-d*t)) := by
  obtain ⟨C,d,hC,hd,h⟩ := uniform_inserted hf
  refine ⟨d,hd,isBigO_iff.mpr ⟨C,?_⟩⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have he : 0 < t := by linarith
  rw [Real.norm_eq_abs,Real.abs_exp]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun a => insertedHeat hf a t) (s := Ioc (0:ℝ) 1) (by simp)
    (fun a ha => h a ⟨ha.1.le,ha.2⟩ t he)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (div_le_self hC (by nlinarith)) (Real.exp_pos _).le)

variable {hf}
theorem averaged_continuous (hm : TraceMeasurable hf) :
    ContinuousOn (averagedHeat hf) (Ioi 0) := by
  obtain ⟨C,d,hC,hd,h⟩ := uniform_inserted hf
  intro t ht
  have ht' : 0 < t := ht
  have hn : Ioi (t/2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht')
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := fun u a => insertedHeat hf a u)
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (bound := fun _ => C/(t/2)^2) ?_ ?_
      (integrable_const _) ?_
  · filter_upwards [hn] with u hu
    exact (hm u ((half_pos ht').trans hu)).aestronglyMeasurable
  · filter_upwards [hn] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hu' : 0 < u := (half_pos ht').trans hu
    apply (h a ⟨ha.1.le,ha.2⟩ u hu').trans
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ C/u^2)
      (Real.exp_le_one_iff.mpr (by nlinarith : -d*u ≤ 0))).trans
    exact div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_left₀ (half_pos ht').le (le_of_lt hu) 2)
  · exact ae_of_all _ fun a => (inserted_continuous hf a).continuousAt (isOpen_Ioi.mem_nhds ht)

theorem measurable_trace_product (hm : TraceMeasurable hf) :
    AEStronglyMeasurable (fun z : ℝ × ℝ => insertedHeat hf z.2 z.1)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  let T := Ioi (0:ℝ)
  let g : ℝ → ℝ := (T.piecewise id (fun _ => 1))
  have hg : Measurable g := Measurable.piecewise measurableSet_Ioi measurable_id measurable_const
  have ht (t : ℝ) : g t ∈ T := by
    by_cases h : t ∈ T
    · simp [g,h]
    · rw [show g t = 1 by simp [g,h]]
      exact (zero_lt_one : (0:ℝ) < 1)
  let r : ℝ → T := fun t => ⟨g t,ht t⟩
  have hr : Measurable r := hg.subtype_mk
  have hu := measurable_uncurry_of_continuous_of_measurable
    (u := fun t : T => fun a => insertedHeat hf a t)
    (fun a => continuousOn_iff_continuous_restrict.mp (inserted_continuous hf a))
    (fun t => hm t t.property)
  refine (hu.comp ((hr.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioi)] with z hz
  have he : g z.1 = z.1 := Set.piecewise_eq_of_mem _ _ _ hz
  exact congrArg (insertedHeat hf z.2) he

end DiskDet.Sobolev.Spectral

