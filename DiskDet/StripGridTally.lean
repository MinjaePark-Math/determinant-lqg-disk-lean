import DiskDet.StripGridRecord

/-! Almost sure convergence of the weighted grid observation for each bounded continuous path test. -/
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


theorem tally_eq {f : Motion} (h : Wins (level a f) n i) (F : Motion → ℝ≥0∞) :
    tally a n F f = (Icc (0:ℝ) 1).indicator
      (fun t => ENNReal.ofReal (exp (drift a * level a f t)) * F (viewAt a f t)) (tick n i) := by
  have hz (j : ℤ) (hj : j ≠ i) : term a n F (tick n j) f = 0 := by
    rw [term,indicator_of_notMem (mt (record_iff f a n j).mp (fun g => hj (g.unique h))),mul_zero]
  by_cases hi : i ∈ places n
  · rw [tally,Finset.sum_eq_single_of_mem i hi (fun j _ => hz j),indicator_of_mem (at_window.mp hi),
      term,indicator_of_mem ((record_iff _ _ _ _).mpr h)]
  rw [tally,Finset.sum_eq_zero (fun j hj => hz j (fun e => hi (e ▸ hj))),
    indicator_of_notMem (mt at_window.mpr hi)]

theorem tail_gap (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∃ R : ℝ, 0 ≤ R ∧
      ∀ t, R < |t| → level a (path A ω) t < level a (path A ω) 0 := by
  filter_upwards [negative_ends A ha,path_zero A] with ω h k
  obtain ⟨r,hr⟩ := h
  refine ⟨r,by positivity,fun t ht => (hr t ht).trans_lt ?_⟩
  rw [level,k,abs_zero,mul_zero,sub_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos (drift_pos ha)))
    (lt_of_le_of_lt (Nat.cast_nonneg _) ht)

theorem tally_limit (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Continuous F) :
    ∀ᵐ ω ∂freeSource, Tendsto (fun n => tally a n F (path A ω)) atTop
      (𝓝 (peakWeight A ha ω * F (centeredPath A ha ω))) := by
  filter_upwards [tail_gap A ha,peakTime_spec A ha] with ω hw h
  obtain ⟨R,hR,hh⟩ := hw
  choose p hp using winner hR hh
  let T := peakTime A ha ω
  let f := path A ω
  have hu (t) (ht : level a f T ≤ level a f t) : t = T :=
    (h t).mp (fun z => (((h T).mpr rfl) z).trans ht)
  have hc : Continuous (level a f) := f.continuous.sub (continuous_const.mul continuous_abs)
  have ht := winners_tend hc hh hu hp
  have he := window_eventually hu hp ht
  by_cases hb : T ∈ Icc (0:ℝ) 1
  · have h₀ := ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
      (((hc.tendsto T).comp ht).const_mul (drift a)))
    have h₁ := ((hf.comp (view_cont a f)).tendsto T).comp ht
    rw [peakWeight,indicator_of_mem hb]
    refine (ENNReal.Tendsto.mul h₀ (.inl (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
      h₁ (.inr ENNReal.ofReal_ne_top)).congr' ?_
    filter_upwards [he] with n hn
    rw [tally_eq (hp n),indicator_of_mem (at_window.mp (hn.mpr hb))]
    rfl
  rw [peakWeight,indicator_of_notMem hb,zero_mul]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with n hn
  rw [tally_eq (hp n),indicator_of_notMem (mt at_window.mpr (mt hn.mp hb))]


end Contest
end DiskDet.DiameterGreen.Grid
