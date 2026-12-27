import DiskDet.StripMirrorSum

/-! When a continuous path crosses before the horizon, its first observed overshoot vanishes. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Mirror
variable {F : ℝ → ℝ≥0∞} {s : ℝ}

variable {J : ℝ → ℝ → ℝ≥0∞}

theorem seen (ht : 0 ≤ t) (h : f ∉ live x t) :
    ∀ᶠ n in atTop, ∃ k, f ∈ first 0 x n k ∧ time n k ≤ t := by
  rw [live_iff ht] at h
  push Not at h
  obtain ⟨s,hs,hx⟩ := h
  have hh := (f.continuous.continuousAt.tendsto.comp (tick_floor s)).eventually
    (lt_mem_nhds hx)
  filter_upwards [hh] with n hn
  let j := ⌊s * ((n:ℝ)+1)⌋.toNat
  have he : time n j = tick n ⌊s * ((n:ℝ)+1)⌋ := by
    have hp : 0 ≤ s := hs.1
    unfold j
    rw [time,tick,← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  have hj : time n j ≤ t := by
    rw [he]
    exact ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (Int.floor_le _)).trans hs.2
  have hx' : x < walk 0 f (time n j) := by
    simp only [walk,zero_mul,add_zero,he]
    exact hn
  have hr : f ∈ hit 0 x n := ⟨j,hx'⟩
  rw [hit_union,mem_iUnion] at hr
  obtain ⟨k,hk⟩ := hr
  have he' : k ≤ j := le_of_not_gt fun h => hx'.not_ge (hk.2 _ h)
  exact ⟨k,hk,((time_mono n).monotone he').trans hj⟩

theorem sample_limit (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : f 0 = 0)
    (hj : Continuous (Function.uncurry J)) :
    Tendsto (fun n => sample x t n J f) atTop
      (𝓝 ((live x t)ᶜ.indicator (fun g => J x (g t)) f)) := by
  by_cases h : f ∈ live x t
  · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr h)]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => (sample_zero ?_ J).symm)
    rintro ⟨k,hk,hm⟩
    have hp := hk.1
    simp only [walk,zero_mul,add_zero] at hp
    exact hp.not_ge ((live_iff ht).mp h _ ⟨time_nn _ _,hm⟩)
  rw [Set.indicator_of_mem (show f ∈ (live x t)ᶜ from h)]
  have hc : Continuous (fun y => J y (f t)) := hj.comp (continuous_id.prodMk continuous_const)
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hV)
  filter_upwards [seen ht h,overshoot hf 0 t hε] with n hn hm
  obtain ⟨k,hk,hk'⟩ := hn
  rw [mem_preimage,sample_at hk hk']
  apply he
  rw [Metric.mem_ball,Real.dist_eq]
  have hlo := hk.1
  have hhi := hm x hx k hk hk'
  simp only [walk,zero_mul,add_zero] at hlo hhi
  rw [abs_of_pos (sub_pos.mpr hlo)]
  linarith

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
