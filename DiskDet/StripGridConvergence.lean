import DiskDet.StripGridTally

/-! Dominated convergence of the weighted grid laws on bounded continuous tests. -/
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


theorem envelope (ha : a ∈ Ioo (0:ℝ) 2) :
    ∃ G : Ω → ℝ≥0∞, (∫⁻ ω, G ω ∂freeSource) ≠ ∞ ∧ ∀ ω, ∀ t ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal (exp (drift a * level a (path A ω) t)) ≤ G ω := by
  let d := drift a
  let r := d⁻¹
  have hd : 0 < d := drift_pos ha
  have hr : 0 < r := inv_pos.mpr hd
  let S := Finset.range (⌊1/r^2⌋₊ + 1)
  let f := fun (j : ℕ) => segmentCost A d r (j*r^2)
  refine ⟨fun ω => ∑ j ∈ S, f j ω,?_,?_⟩
  · rw [lintegral_finset_sum S (fun _ _ => segmentCost_meas A _ _ _)]
    exact (ENNReal.sum_lt_top.mpr (fun _ _ => (segmentCost_int A d _ hr).lt_top)).ne
  intro ω t ht
  obtain ⟨j,hj,hs⟩ := segment_cover hr ht
  refine le_trans ?_ ((segment_bound A hd hr (mul_inv_cancel₀ hd.ne') ω hs).trans
    (Finset.single_le_sum (f := fun i => f i ω) (fun _ _ => zero_le _) hj))
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg hd.le (abs_nonneg _))) hd.le))

def total (a : ℝ) (n : ℕ) (F : Motion → ℝ≥0∞) :=
  ∫⁻ ω, tally a n F (path A ω) ∂freeSource

theorem total_limit (ha : a ∈ Ioo (0:ℝ) 2) {F : Motion → ℝ≥0∞} (hf : Continuous F)
    {b : ℝ≥0∞} (hb : b ≠ ∞) (hF : ∀ x, F x ≤ b) :
    Tendsto (fun n => total A a n F) atTop (𝓝 (∫⁻ f, F f ∂centeredMeasure A ha)) := by
  obtain ⟨G,hg,h⟩ := envelope A ha
  rw [centeredMeasure,lintegral_map hf.measurable (centered_meas A ha),
    lintegral_withDensity_eq_lintegral_mul _ (peakWeight_meas A ha)
      (show Measurable (fun ω => F (centeredPath A ha ω)) from hf.measurable.comp (centered_meas A ha))]
  refine tendsto_lintegral_of_dominated_convergence (fun ω => G ω * b)
    (fun n => (tally_meas a n hf.measurable).comp (path_meas A)) ?_ ?_ (tally_limit A ha hf)
  · intro n
    filter_upwards [tail_gap A ha] with ω hw
    obtain ⟨R,hR,hh⟩ := hw
    obtain ⟨i,hi⟩ := winner hR hh n
    rw [tally_eq hi]
    by_cases ht : tick n i ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ht]
      exact mul_le_mul' (h ω _ ht) (hF _)
    rw [indicator_of_notMem ht]
    exact zero_le _
  rw [lintegral_mul_const' _ _ hb]
  exact ENNReal.mul_ne_top hg hb

end Contest
end DiskDet.DiameterGreen.Grid
