import DiskDet.StripPinReadback

/-! Uniform covariance error in the boundary change of normalization. -/
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Semicircle HarmonicMass Sobolev
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (A : SmoothBasis) {r : ℝ}

open TripleAction.Palm.MarkLimit
variable (q : ℝ)

open Real UniformEmbedding TripleAction.Strip.Radius.Fixed
variable {a : ℝ}

theorem at_edge {x : ℝ} (hx : x ≠ 0) :
    CayleyKernel.offset (edge x).val = correction x - pin x := by
  obtain ⟨hr,ht,hj⟩ := atLine_eval hx
  change CayleyKernel.offset (atLine x).val = _
  rw [boundary_offset hr,hj,ht,pin,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total 1 |x| with h|h
  · rw [max_eq_right h,abs_of_nonneg (log_nonneg h)]
    ring
  rw [max_eq_left h,log_one,abs_of_nonpos (log_nonpos (abs_nonneg _) h)]
  ring

def edgeShift (z : Boundary) := CayleyKernel.offset z.val - unitShift

theorem edgeShift_cont : Continuous edgeShift :=
  (offset_continuous.comp continuous_subtype_val).sub continuous_const

theorem pin_error (hr : 0 < r) {x : ℝ} (hx : x ≠ 0) :
    |pinCov A x r - edgeShift (edge x)| ≤ 4*r := by
  have h : avg x r pin = 2 * avg x r (Semicircle.truncated 0 1) := by
    rw [← avg_mul]
    simp [Semicircle.truncated]
    rfl
  rw [pinCov,general_cov A x 0 hr one_pos,edgeShift,at_edge hx,pin_shift,pinEnergy_eq,abs_le]
  have hl := abs_le.mp (avg_pin_error x hr)
  have hu := abs_le.mp (correction_error x hr)
  constructor <;> linarith

theorem adjust_push {p : FreeSample → Prop} (hp : ∀ᵐ ω ∂freeSource, p ω) :
    ∀ᵐ ω ∂freeSource, p (adjust A q ω) := by
  rw [← weighted_ae A q]
  exact (adjust_law A q).quasiMeasurePreserving.ae hp

theorem average_error (hr : 0 < r) :
    ∀ᵐ ω ∂freeSource, ∀ᵐ x : ℝ ∂volume,
      |jointAverage A r (x,adjust A q ω) - jointAverage A r (x,ω) -
        q * edgeShift (edge x)| ≤ |q| * (4*r) := by
  have hm := jointAverage_meas A hr
  apply (Measure.ae_ae_comm (p := fun x ω =>
      |jointAverage A r (x,adjust A q ω) - jointAverage A r (x,ω) -
        q * edgeShift (edge x)| ≤ |q| * (4*r)) (measurableSet_le
    (((hm.comp (measurable_fst.prodMk ((adjust_meas A q).comp measurable_snd))).sub hm).sub
      (measurable_const.mul ((edgeShift_cont.comp edge_cont).measurable.comp measurable_fst))).abs
      measurable_const)).mp
  filter_upwards [line_regular] with x hx
  filter_upwards [jointAverage_ae A x hr,adjust_push A q (jointAverage_ae A x hr),
    adjust_mean A q x hr] with ω h k e
  change jointAverage A r (x,adjust A q ω) = fullMean A x r (adjust A q ω) at k
  rw [h,k,e,add_sub_cancel_left,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (pin_error A hr hx.1) (abs_nonneg _)

end DiskDet.DiameterGreen
