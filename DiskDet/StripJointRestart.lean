import DiskDet.StripJointFuture

/-! The exact conditional expectation identity for any nonnegative measurable functional. -/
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

variable {G H : Motion → ℝ≥0∞}

namespace Joint
open scoped BoundedContinuousFunction

theorem open_ne (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, openMass A a t f ≠ 0 := by
  filter_upwards [alive_pos A ha ht] with f hf
  rw [← open_eq A ha] at hf
  exact fun h => hf.ne' (by rw [h,ENNReal.toReal_zero])

theorem restart_identity (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t)
    {J : Motion × Motion → ℝ≥0∞} (hj : Measurable J) :
    (∫⁻ f, J (splitAt t f) ∂(rightLaw A ha).toMeasure) =
      ∫⁻ f, (∫⁻ g in stay (-f t), J (history t f,g) ∂process A a) / openMass A a t f
        ∂(rightLaw A ha).toMeasure := by
  let U := fun z : Motion × Motion => (openMass A a t z.1)⁻¹ * J z
  have hu : Measurable U := ((open_meas A ha t).comp measurable_fst).inv.mul hj
  have he := congrArg (fun μ => ∫⁻ z, U z ∂μ) (joint_law A ha ht.le)
  dsimp only at he
  rw [weighted_eval A ha t hu,linked_eval A ha ht.le hu] at he
  have hs (f) : openMass A a t (history t f) = openMass A a t f := by
    rw [openMass,hist_eval ht.le]; rfl
  refine Eq.trans (lintegral_congr_ae ?_) (he.trans (lintegral_congr ?_))
  · filter_upwards [open_ne A ha ht] with f hf
    change J (splitAt t f) = openMass A a t f *
      ((openMass A a t (history t f))⁻¹ * J (splitAt t f))
    rw [hs,← mul_assoc,ENNReal.mul_inv_cancel hf (measure_ne_top _ _),one_mul]
  intro f
  have hgm : Measurable (fun g => J (history t f,g)) := hj.comp
    (measurable_const.prodMk measurable_id)
  simp only [U,hs,lintegral_const_mul _ hgm,div_eq_mul_inv]
  exact mul_comm _ _

end Joint

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
