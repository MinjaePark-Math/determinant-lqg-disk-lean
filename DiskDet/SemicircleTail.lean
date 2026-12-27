import DiskDet.SemicircleGlobal

/-! # Integrable test functions and control near the Cayley pole -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "M" => FiniteMeasure Boundary
variable {a : ℝ} {g f : Boundary → ℝ}

def radialCircle (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) : M := Barrier.Shift.circle ha ω.2

theorem radialCircle_meas (ha : a ∈ Ioo (0:ℝ) 2) :
    Measurable (fun ω => (radialCircle ha ω : Measure Boundary)) :=
  (Barrier.Shift.circle_meas ha).comp measurable_snd

theorem radialCircle_intensity (ha : a ∈ Ioo (0:ℝ) 2) :
    freeSource.bind (fun ω => (radialCircle ha ω : Measure Boundary)) = arcLaw := by
  obtain ⟨s,hs,hl⟩ := Barrier.Shift.circle_subseq ha
  have h := Barrier.intensity ha.1 ha.2 hs.tendsto_atTop (Barrier.Shift.circle_meas ha) hl
  have hm : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  ext U hU
  rw [← h,Measure.bind_apply hU (radialCircle_meas ha).aemeasurable,
    Measure.bind_apply hU (Barrier.Shift.circle_meas ha).aemeasurable]
  exact hm.lintegral_comp ((Measure.measurable_coe hU).comp (Barrier.Shift.circle_meas ha))

theorem edge_avoids (x : ℝ) : pole ≠ edge x := by
  intro h
  have he := congrArg Subtype.val h.symm
  change ((x : ℂ) - Complex.I) / (x + Complex.I) = 1 at he
  have hh := congrArg Complex.im ((div_eq_iff (den (by simp))).mp he)
  norm_num at hh

theorem line_avoids : ∀ᵐ z ∂lineLaw.map edge, pole ≠ z := by
  have hm : MeasurableSet {z : Boundary | pole ≠ z} := by
    convert (measurableSet_singleton pole).compl using 1
    ext z
    exact ne_comm
  rw [ae_map_iff edge_cont.measurable.aemeasurable hm]
  exact ae_of_all _ edge_avoids

def evalTest (g : Boundary → ℝ) (ν : Ω → M) (ω : Ω) :=
  ∫ z, g z ∂(ν ω : Measure Boundary)

theorem continuous_test_integrable {μ : Measure Boundary} [IsFiniteMeasure μ] (hg : Continuous g) :
    Integrable g μ := (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩).integrable _

variable {ν : Ω → M} {μ : Measure Boundary} [IsFiniteMeasure μ]

theorem evalTest_meas (hm : Measurable (fun ω => (ν ω : Measure Boundary))) (hg : Continuous g) :
    Measurable (evalTest g ν) := by
  unfold evalTest
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (continuous_test_integrable hg)]
  exact ((Measure.measurable_lintegral hg.measurable.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral hg.measurable.neg.ennreal_ofReal).comp hm).ennreal_toReal

theorem mean_test (hm : Measurable (fun ω => (ν ω : Measure Boundary)))
    (he : freeSource.bind (fun ω => (ν ω : Measure Boundary)) = μ)
    (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    Integrable (evalTest g ν) freeSource ∧
      (∫ ω, evalTest g ν ω ∂freeSource) = ∫ z, g z ∂μ := by
  let F := fun ω => ∫⁻ z, ENNReal.ofReal (g z) ∂(ν ω : Measure Boundary)
  have hF : Measurable F := (Measure.measurable_lintegral hg.measurable.ennreal_ofReal).comp hm
  have h : (∫⁻ ω, F ω ∂freeSource) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    rw [← he,Measure.lintegral_bind hm.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable]
  have hv : evalTest g ν = fun ω => (F ω).toReal := by
    funext ω
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable
  rw [hv]
  constructor
  · exact integrable_toReal_of_lintegral_ne_top hF.aemeasurable
      (h.trans_lt (continuous_test_integrable hg).lintegral_lt_top).ne
  rw [integral_toReal hF.aemeasurable
    (ae_of_all _ fun ω => (continuous_test_integrable (μ := (ν ω : Measure Boundary)) hg).lintegral_lt_top),h]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hg.aestronglyMeasurable).symm

theorem evalTest_integrable (hm : Measurable (fun ω => (ν ω : Measure Boundary)))
    (he : freeSource.bind (fun ω => (ν ω : Measure Boundary)) = μ)
    (hg : Continuous g) : Integrable (evalTest g ν) freeSource := by
  apply (mean_test hm he hg.norm (fun _ => norm_nonneg _)).1.mono'
    (evalTest_meas hm hg).aestronglyMeasurable
  exact ae_of_all _ fun ω => norm_integral_le_integral_norm _

theorem test_difference (hm : Measurable (fun ω => (ν ω : Measure Boundary)))
    (he : freeSource.bind (fun ω => (ν ω : Measure Boundary)) = μ)
    (hg : Continuous g) (hf : Continuous f) :
    (∫ ω, |evalTest g ν ω - evalTest f ν ω| ∂freeSource) ≤ ∫ z, |g z - f z| ∂μ := by
  have h := mean_test hm he (hg.sub hf).abs (fun _ => abs_nonneg _)
  rw [← h.2]
  apply integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) h.1
  filter_upwards with ω
  unfold evalTest
  rw [← integral_sub (continuous_test_integrable hg) (continuous_test_integrable hf)]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := (ν ω : Measure Boundary)) (fun z => g z - f z))

def trimTest (g : Boundary → ℝ) (n : ℕ) (z : Boundary) :=
  g z * max 0 (min 1 ((n:ℝ) * dist z pole - 1))

theorem trim_cont (hg : Continuous g) (n : ℕ) : Continuous (trimTest g n) := by
  unfold trimTest
  fun_prop

theorem trim_local (g : Boundary → ℝ) (n : ℕ) :
    ∀ᶠ z in 𝓝 pole, trimTest g n z = 0 := by
  have hc : Continuous (fun z => (n:ℝ) * dist z pole) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show (n:ℝ)*dist pole pole < 1 by simp))]
    with z hz
  simp only [trimTest,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hz.le)),mul_zero]

theorem trim_limit (hg : Continuous g) (hp : ∀ᵐ z ∂μ, pole ≠ z) :
    Tendsto (fun n => ∫ z, |g z - trimTest g n z| ∂μ) atTop (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : Boundary, (0:ℝ) ∂μ := by simp
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => (hg.sub (trim_cont hg n)).abs.aestronglyMeasurable) (continuous_test_integrable hg).norm
  · intro n
    filter_upwards with z
    let t := max 0 (min 1 ((n:ℝ) * dist z pole - 1))
    have ht : 0 ≤ t := le_max_left _ _
    have ht' : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Real.norm_eq_abs,abs_abs,trimTest,← mul_one_sub,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by change -1 ≤ 1-t; linarith,
      by change 1-t ≤ 1; linarith⟩)
  filter_upwards [hp] with z hz
  have hd : 0 < dist z pole := dist_pos.mpr (Ne.symm hz)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / dist z pole))]
    with n hn
  have h : 1 ≤ (n:ℝ)*dist z pole - 1 := by linarith [(div_le_iff₀ hd).mp hn]
  simp [trimTest,min_eq_left h]

end DiskDet.Semicircle
end
