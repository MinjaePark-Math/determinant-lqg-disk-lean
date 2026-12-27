import DiskDet.SemicirclePinAverage
import DiskDet.SemicircleArclength

/-! # Angular substitution onto the imaginary diameter
The pullback of the unit semicircle average is a truncated Cauchy
density. The same formula applies to the continuous Green potential
and to the test functions in the Dirichlet pairing. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open Real Metric

def diameterAngle (y : ℝ) := angle y + π/2

theorem diameter_left : diameterAngle (-1) = 0 := by
  rw [diameterAngle,angle,arctan_neg,arctan_one]
  ring

theorem diameter_right : diameterAngle 1 = π := by
  rw [diameterAngle,angle,arctan_one]
  ring

theorem diameter_chart (y : ℝ) :
    chart (circleMap 0 1 (diameterAngle y)) = Complex.I * y := by
  have he := congrArg Subtype.val (turn_angle y)
  change -Complex.exp ((angle y:ℂ) * Complex.I) = chart y at he
  have hc : circleMap 0 1 (diameterAngle y) = -chart y * Complex.I := by
    rw [← he,neg_neg,diameterAngle,circleMap,zero_add,Complex.ofReal_one,one_mul,
      Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hn : (y:ℂ)+Complex.I ≠ 0 := den (by simp)
  have hd : 1 - chart y = 2 * Complex.I / (y+Complex.I) := by
    unfold chart
    field_simp
    ring
  have hz : -chart y * Complex.I + Complex.I ≠ 0 := by
    rw [show -chart y * Complex.I + Complex.I = (1-chart y)*Complex.I by ring,hd]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn)
      Complex.I_ne_zero
  rw [hc,chart,div_eq_iff hz]
  unfold chart
  field_simp
  linear_combination -2 * (y:ℂ) * Complex.I_sq

theorem diameter_average {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    avg 0 1 (f ∘ chart) =
      ∫ y in (-1:ℝ)..1, f (Complex.I * y) * (2 / (π * (1+y^2))) := by
  let g := fun θ => f (chart (circleMap 0 1 θ))
  have hm : Monotone diameterAngle := fun u v huv =>
    add_le_add_right (mul_le_mul_of_nonneg_left (arctan_mono huv)
      (by norm_num : (0:ℝ) ≤ 2)) _
  have hg : ContinuousOn g (diameterAngle '' uIcc (-1) 1) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
    have ht : diameterAngle y ∈ Icc 0 π :=
      ⟨diameter_left.symm.le.trans (hm hy.1),(hm hy.2).trans diameter_right.le⟩
    have hi : 0 ≤ (circleMap 0 1 (diameterAngle y)).im := by
      simpa using arch_im 0 one_pos ht
    have hc : ContinuousAt (fun t => chart (circleMap 0 1 t)) (diameterAngle y) :=
      (chart_cont hi).comp (continuous_circleMap _ _).continuousAt
    refine ContinuousWithinAt.comp (f := fun t => chart (circleMap 0 1 t)) (x := diameterAngle y) (g := f)
      (hf _ (mem_closedBall_zero_iff.mpr (chart_le hi)))
      (hc.continuousWithinAt (s := diameterAngle '' uIcc (-1) 1)) ?_
    rintro _ ⟨w,hw,rfl⟩
    change chart (circleMap 0 1 (diameterAngle w)) ∈ closedBall 0 1
    rw [diameter_chart,mem_closedBall_zero_iff,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hw
    exact abs_le.mpr hw
  have he := intervalIntegral.integral_comp_mul_deriv' (a := -1) (b := 1)
    (f := diameterAngle) (f' := fun y => 2 * (1/(1+y^2)))
    (fun y _ => ((Real.hasDerivAt_arctan y).const_mul 2).add_const _)
    (show Continuous (fun y : ℝ => 2 * (1/(1+y^2))) by fun_prop (disch := intro x; positivity)).continuousOn hg
  rw [diameter_left,diameter_right] at he
  change π⁻¹ * (∫ t in (0:ℝ)..π, g t) = _
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Function.comp_apply,g,diameter_chart]
  field_simp

theorem trace_diameter (t : Test) :
    coefficient t (unitCorrection + unitShift • oneImage) =
      ∫ y in (-1:ℝ)..1, t.val (Complex.I * y) * (2 / (π * (1+y^2))) := by
  rw [unitCorrection_coefficient]
  exact diameter_average (smooth t).continuous.continuousOn

theorem pinD_diameter :
    avg 0 1 (pinD ∘ chart) =
      ∫ y in (-1:ℝ)..1, pinD (Complex.I * y) * (2 / (π * (1+y^2))) :=
  diameter_average pinD_closed


end DiskDet.Semicircle
end
