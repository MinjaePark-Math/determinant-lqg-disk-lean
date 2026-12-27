import DiskDet.SemicircleRetainedMass

/-! # Uniform control of the shrinking diagonal with two independent radii -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "Pairs" => ℝ × ℝ
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 100000

variable (B : SmoothBasis) {a b r s x y C : ℝ} {k l : ℕ}

local instance (C : ℝ) : IsFiniteMeasure (area C) := by unfold area; infer_instance

def band (n : ℕ) := {p : Pairs | |p.1-p.2| ≤ delta n}

theorem band_meas (n : ℕ) : MeasurableSet (band n) :=
  measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const

theorem band_vanish (hC : 0 ≤ C) (hab : rate a b < 1) (l : ℕ) :
    Tendsto (fun n => ∫⁻ p in band n, ENNReal.ofReal (retainedMajor a b C l p) ∂area C)
      atTop (𝓝 0) := by
  let F := fun p => ENNReal.ofReal (retainedMajor a b C l p)
  have hm : Measurable F := by unfold F retainedMajor; fun_prop
  simp_rw [← lintegral_indicator (band_meas _)]
  have he : (0:ℝ≥0∞) = ∫⁻ _ : Pairs, (0:ℝ≥0∞) ∂area C := by simp
  rw [he]
  refine tendsto_lintegral_of_dominated_convergence F
    (fun n => hm.indicator (band_meas n))
    (fun n => ae_of_all _ fun p => by by_cases h : p ∈ band n <;> simp [h,F])
    (retainedBudget_lt hC hab l).ne ?_
  filter_upwards [good_pair C] with p hp
  have hd := abs_pos.mpr (sub_ne_zero.mpr hp.2.2)
  have hn : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  have hδ : Tendsto delta atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hn
  apply tendsto_const_nhds.congr'
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with n h
  exact (indicator_of_notMem (show p ∉ band n from h.not_ge) _).symm

theorem retained_diagonal (ha : 0 < a) (hb : a < b) (hab : rate a b < 1)
    (hC : 0 ≤ C) (l : ℕ) :
    Tendsto (fun n => ⨆ r : ℝ, ⨆ s : ℝ, ⨆ _ : 0 < r, ⨆ _ : 0 < s,
      ⨆ _ : r ≤ delta l, ⨆ _ : s ≤ delta l,
        ∫⁻ p in band n, retainedKernel B a b r s l p ∂area C) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (band_vanish hC hab l)
    (fun _ => zero_le _) ?_
  intro n
  refine iSup_le fun r => iSup_le fun s => iSup_le fun hr => iSup_le fun hs =>
    iSup_le fun hr' => iSup_le fun hs' => lintegral_mono_ae ?_
  exact ae_restrict_of_ae (retained_bound B ha hb hr hs hr' hs' C)

end DiskDet.Semicircle
end
