import DiskDet.StripSegmentCost

/-! Partition the unit interval on the time scale set by the drift. -/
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


theorem segment_bound {d : ℝ} (hd : 0 < d) (hr : 0 < r) (h : d*r = 1)
    (ω : Ω) {b t : ℝ} (hs : t ∈ Icc b (b + r^2)) :
    ENNReal.ofReal (exp (d * path A ω t)) ≤ segmentCost A d r b ω := by
  rcases le_total (path A ω t) (2 * path A ω b) with h₁|h₁
  · refine le_trans ?_ (le_add_right (le_refl _))
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left h₁ hd.le]))
  have hu : (t-b)/r^2 ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg _),
      (div_le_iff₀ (by positivity : 0 < r^2)).mpr (by linarith [hs.2])⟩
  refine le_trans ?_ (le_add_left (le_refl _))
  refine le_trans ?_ (le_iSup (fun s : Icc (0:ℝ) 1 =>
    ENNReal.ofReal (exp (21/2 * |zoomPath r (recut b (path A ω)) s.val|))) ⟨_,hu⟩)
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  simp only [zoomPath,recut,ContinuousMap.coe_mk,mul_div_cancel₀ _
    (sq_pos_of_pos hr).ne',sub_add_cancel,← eq_inv_of_mul_eq_one_left h]
  have hp := mul_le_mul_of_nonneg_left h₁ hd.le
  linarith [le_abs_self (d * (path A ω t - path A ω b)),
    abs_nonneg (d * (path A ω t - path A ω b))]

theorem segment_cover (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ j ∈ Finset.range (⌊1/r^2⌋₊+1), t ∈ Icc (j*r^2) (j*r^2 + r^2) := by
  have h : 0 < r^2 := by positivity
  refine ⟨⌊t/r^2⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 h.le))),?_,?_⟩
  · exact (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg ht.1 h.le))
  · linarith [(div_lt_iff₀ h).mp (Nat.lt_floor_add_one (t/r^2))]

end DiskDet.DiameterGreen.Grid
