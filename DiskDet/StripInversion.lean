import DiskDet.StripDilation
import DiskDet.StripBrownian
import DiskDet.StripTwoPoles

/-! Sublinear growth via time inversion of the two-sided process. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

theorem inversion_cov (s t : ℝ) :
    |s| * |t| * (|s⁻¹| + |t⁻¹| - |s⁻¹ - t⁻¹|) = |s| + |t| - |s-t| := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht]
  rw [show s⁻¹ - t⁻¹ = (t-s)/(s*t) by field_simp,abs_div,abs_mul,abs_inv,abs_inv,abs_sub_comm t s]
  field_simp [abs_ne_zero.mpr hs,abs_ne_zero.mpr ht]
  ring

def rationalPath (ω : FreeSample) (j : ℚ) := path A ω (j:ℝ)
def inverted (ω : FreeSample) (j : ℚ) := |(j:ℝ)| * path A ω (j:ℝ)⁻¹

theorem rational_meas : Measurable (rationalPath A) :=
  measurable_pi_lambda _ fun _ => eval_meas A _

theorem inverted_meas : Measurable (inverted A) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (eval_meas A _)

theorem inversion_law : freeSource.map (rationalPath A) = freeSource.map (inverted A) := by
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => (freeSource.map (inverted A)).map (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm (rational_meas A),Measure.map_map hm (inverted_meas A)]
  let t := fun i : J => (i.val:ℝ)
  let X := fun i => radial A (t i)
  let Y := fun i => |t i| • radial A (t i)⁻¹
  have he : freeSource.map (fun ω i => X i ω) = freeSource.map (fun ω i => Y i ω) := by
    apply linear_law (X := X) (Y := Y) (fun i => radial_meas A (t i))
      (fun i => (measurable_const (a := |t i|)).smul (radial_meas A (t i)⁻¹))
      (fun i => radial_memLp A (t i)) (fun i => (radial_memLp A (t i)⁻¹).const_smul |t i|)
      (fun i => radial_linear A (t i)) (fun i => (radial_linear A (t i)⁻¹).smul |t i|)
    intro i j
    unfold X Y
    rw [covariance_smul_left,covariance_smul_right,radial_cov,radial_cov,← mul_assoc,
      inversion_cov]
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr fun i => modification A (t i)] with ω h
    exact funext h
  filter_upwards [ae_all_iff.mpr fun i => modification A (t i)⁻¹] with ω h
  exact funext fun i => congrArg (|t i| * ·) (h i).symm

end DiskDet.DiameterGreen.Grid
