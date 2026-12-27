import DiskDet.StripEntranceLimit

/-! The full transform at a positive time when the surviving path starts at zero. -/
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

namespace Transfer
variable {b c u v : ℝ}

theorem average_start (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : b ≤ drift a) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) (h : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => average A ha c b (v n)) atTop (𝓝 1) := by
  have he : (∫⁻ f, ENNReal.ofReal (entrance (drift a) c b (-f 0))
      ∂(rightLaw A ha).toMeasure) = 1 := by
    refine Eq.trans (lintegral_congr_ae (g := fun _ => 1) ?_) (by simp)
    filter_upwards [right_zero A ha] with f hf
    simp [entrance,hf]
  rw [← he]
  exact average_limit A ha hb hc hl hv h

theorem average_interior (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : b ≤ drift a) (ht : 0 < t) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (h : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => average A ha c b (v n)) atTop (𝓝 (average A ha c b t)) := by
  have he : (∫⁻ f, ENNReal.ofReal (entrance (drift a) c b (-f t))
      ∂(rightLaw A ha).toMeasure) = average A ha c b t := by
    apply lintegral_congr_ae
    filter_upwards [right_neg A ha ht] with f hf
    simp only [entrance,if_neg (neg_pos.mpr hf).ne',observable]
  rw [← he]
  exact average_limit A ha hb hc hl hv h

theorem entrance_law (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (hl : b ≤ drift a) (ht : 0 < t) :
    average A ha c b t = ENNReal.ofReal (step (drift a) c b t) := by
  let v := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hv (n) : 0 < v n := by unfold v; positivity
  have h : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Tendsto (fun n => v n + t) atTop (𝓝 t) := by
    simpa only [zero_add] using h.add_const t
  have hs := scale_pos hc ht.le
  have hb' : b / scale c t ≤ drift a := (div_le_self hb.le (scale_ge hc ht.le)).trans hl
  have h₁ := average_interior A ha hb hc hl ht (fun n => add_pos (hv n) ht) hz
  have h₂ := average_start A ha (div_pos hb hs) (div_nonneg hc hs.le) hb' hv h
  have h₃ := ENNReal.Tendsto.const_mul h₂
    (a := ENNReal.ofReal (step (drift a) c b t)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_one] at h₃
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₃
  apply Eventually.of_forall
  intro n
  simpa only [one_mul,average] using history_step A ha hb hc ht (hv n)
    (H := fun _ => 1) measurable_const

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
