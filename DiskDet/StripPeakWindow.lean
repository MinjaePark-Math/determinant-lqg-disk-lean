import DiskDet.StripRadialStationary

/-! Disintegrating horizontal translations using a unit interval of maximizing times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

variable {a : ℝ}

def window := peakIn 2 (Icc 0 1)
theorem window_meas : MeasurableSet window := (peak_closed 2 isCompact_Icc).measurableSet

theorem window_spec (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∀ c b, along b (absolutePath A (drift a) (ω,c)) ∈ window ↔
      peakTime A ha ω - b ∈ Icc (0:ℝ) 1 := by
  filter_upwards [peakTime_spec A ha] with ω h c b
  have he (s : ℝ) : topAt 2 (along b (absolutePath A (drift a) (ω,c))) s ↔
      s + b = peakTime A ha ω := by
    rw [← h]
    simp only [topAt,along,absolutePath,realize,ContinuousMap.coe_mk,drift_zero,zero_mul,sub_zero,
      add_le_add_iff_right]
    exact ⟨fun hs t => by simpa only [sub_add_cancel] using hs (t-b),fun hs t => hs (t+b)⟩
  constructor
  · rintro ⟨s,hs,h'⟩
    rwa [← (he s).mp h',add_sub_cancel_right]
  exact fun hs => ⟨_,hs,(he _).mpr (sub_add_cancel _ _)⟩

theorem window_mass (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ f ∂radialMeasure A (drift a), ∀ w : ℝ≥0∞,
      (∫⁻ b : ℝ, window.indicator (fun _ => w) (along (-b) f)) = w := by
  rw [← absolute_law]
  have h := (Measure.quasiMeasurePreserving_fst (μ := freeSource)
    (ν := constantMeasure (drift a))).ae (window_spec A ha)
  have ho : Measurable (fun z : Motion × ℝ => along (-z.2) z.1) := by
    apply eval_embed.measurable_comp_iff.mp
    exact measurable_pi_lambda _ fun j =>
      (show Continuous (fun z : Motion × ℝ => z.1 ((j:ℝ) + -z.2)) from
        continuous_fst.eval (continuous_const.add continuous_snd.neg)).measurable
  have hh : ∀ᵐ f ∂(freeSource.prod (constantMeasure (drift a))).map (absolutePath A (drift a)),
      (∫⁻ b : ℝ, window.indicator (fun _ => (1:ℝ≥0∞)) (along (-b) f)) = 1 := by
    have hm : Measurable (fun f : Motion => ∫⁻ b : ℝ,
        window.indicator (fun _ => (1:ℝ≥0∞)) (along (-b) f)) :=
      ((measurable_const.indicator window_meas).comp ho).lintegral_prod_right'
    apply (ae_map_iff (absolute_meas A _).aemeasurable
      (hm (measurableSet_singleton 1))).mpr
    filter_upwards [h] with z hz
    have he : (fun b => window.indicator (fun _ => (1:ℝ≥0∞))
        (along (-b) (absolutePath A (drift a) z))) =
        fun b => (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ≥0∞)) (peakTime A ha z.1+b) := by
      funext b
      have ht := hz z.2 (-b)
      rw [sub_neg_eq_add] at ht
      by_cases hb : peakTime A ha z.1 + b ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem (ht.mpr hb),indicator_of_mem hb]
      rw [indicator_of_notMem (mt ht.mp hb),indicator_of_notMem hb]
    simp only [he,lintegral_add_left_eq_self,lintegral_indicator_const measurableSet_Icc,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul,mem_singleton_iff]
  filter_upwards [hh] with f hf w
  have hfun : Measurable (fun b : ℝ => along (-b) f) := ho.comp measurable_prodMk_left
  have hw (b : ℝ) : window.indicator (fun _ => w) (along (-b) f) =
      w * window.indicator (fun _ => (1:ℝ≥0∞)) (along (-b) f) := by
    by_cases h₁ : along (-b) f ∈ window <;> simp [h₁]
  simp_rw [hw]
  rw [lintegral_const_mul _ (show Measurable (fun b => window.indicator
    (fun _ => (1:ℝ≥0∞)) (along (-b) f)) from (measurable_const.indicator window_meas).comp hfun),
    hf,mul_one]

end DiskDet.DiameterGreen.Grid
