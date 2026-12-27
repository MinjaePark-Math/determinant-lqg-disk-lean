import DiskDet.StripInversion

/-! Sublinear growth via time inversion of the two-sided process. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

theorem path_zero : ∀ᵐ ω ∂freeSource, path A ω 0 = 0 := by
  filter_upwards [modification A 0] with ω h
  exact h.trans (by simp [radial])

def slow (d : ℝ) : Set (ℚ → ℝ) :=
  {f | ∃ n : ℕ, ∀ t : ℚ, (n:ℝ) < |(t:ℝ)| → |f t| ≤ d * |(t:ℝ)|}

theorem slow_meas (d : ℝ) : MeasurableSet (slow d) := by
  simp only [slow,setOf_exists,setOf_forall]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j).abs measurable_const)

theorem inverted_slow {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂freeSource, inverted A ω ∈ slow d := by
  filter_upwards [path_zero A] with ω h
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((path A ω).continuous.continuousAt (x := 0)) d hd
  obtain ⟨n,hn⟩ := exists_nat_gt δ⁻¹
  refine ⟨n,fun t ht => ?_⟩
  have hi : dist (t:ℝ)⁻¹ 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_inv]
    exact inv_lt_of_inv_lt₀ hδ (hn.trans ht)
  have hh := hc hi
  rw [Real.dist_eq,h,sub_zero] at hh
  rw [inverted,abs_mul,abs_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)

theorem sublinear {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂freeSource, ∃ n : ℕ, ∀ t : ℝ, (n:ℝ) < |t| → |path A ω t| ≤ d * |t| := by
  have h : ∀ᵐ f ∂freeSource.map (rationalPath A), f ∈ slow d := by
    rw [inversion_law A]
    exact (ae_map_iff (inverted_meas A).aemeasurable (slow_meas d)).mpr (inverted_slow A hd)
  filter_upwards [ae_of_ae_map (rational_meas A).aemeasurable h] with ω hω
  obtain ⟨n,hn⟩ := hω
  refine ⟨n,fun t ht => ?_⟩
  by_contra! hh
  have ho : IsOpen ({s : ℝ | (n:ℝ) < |s|} ∩ {s : ℝ | d * |s| < |path A ω s|}) :=
    (isOpen_lt continuous_const continuous_id.abs).inter
      (isOpen_lt (continuous_const.mul continuous_id.abs) (path A ω).continuous.abs)
  obtain ⟨u,hu,hv⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t,ht,hh⟩
  exact not_lt.mpr (hn u hu) hv

end DiskDet.DiameterGreen.Grid
