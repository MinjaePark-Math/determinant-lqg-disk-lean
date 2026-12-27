import DiskDet.StripReserve
import DiskDet.StripTwoPoles
import DiskDet.SemicircleFull

/-! The random shift to the diameter pin is correlated with the circle length.
Hölder separates them without resampling either coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

open Semicircle Palm.MarkLimit Real
local notation "Pstd" => Loops.coordinateLaw 1
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def gauge (A : SmoothBasis) (a : ℝ) (x : FreeSample) :=
  ENNReal.ofReal (exp (-(a/2) * fullMean A 0 1 x))

theorem gauge_meas (A : SmoothBasis) (a : ℝ) : Measurable (gauge A a) := by
  have h : Measurable (fullMean A 0 1) :=
    ((Lp.stronglyMeasurable (bulkVector A 0 1)).measurable.comp measurable_fst).add
      ((Lp.stronglyMeasurable (meanVector 0 1)).measurable.comp measurable_snd)
  exact (measurable_const.mul h).exp.ennreal_ofReal

def gaugeBound := ENNReal.ofReal (exp ((fullVariance 0 one_pos).toNNReal.val * (21/4)^2 / 2))

theorem gauge_moment (A : SmoothBasis) {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    (∫⁻ x, gauge A a x ^ (21/4:ℝ) ∂freeSource) ≤ gaugeBound := by
  let t := -(a/2) * (21/4)
  have hg := mgf_gaussianReal (full_gaussian A 0 one_pos) t
  have hi : Integrable (fun x => exp (t * fullMean A 0 1 x)) freeSource :=
    mgf_pos_iff.mp (hg.symm ▸ exp_pos _)
  have he (x : FreeSample) : gauge A a x ^ (21/4:ℝ) =
      ENNReal.ofReal (exp (t * fullMean A 0 1 x)) := by
    rw [gauge,ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
    unfold t
    ring_nf
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  unfold mgf at hg
  rw [hg,zero_mul,zero_add,gaugeBound]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have ht : t^2 ≤ (21/4:ℝ)^2 := by unfold t; nlinarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num)

theorem separate_moment {S : Type*} [MeasurableSpace S] (P : Measure S)
    {X Y : S → ℝ≥0∞} (hx : Measurable X) (hy : Measurable Y) :
    (∫⁻ s, (X s * Y s)^(3/4:ℝ) ∂P) ≤
      (∫⁻ s, X s^(21/4:ℝ) ∂P) ^ (1/7:ℝ) * (∫⁻ s, Y s^(7/8:ℝ) ∂P) ^ (6/7:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (show Real.HolderConjugate 7 (7/6) by norm_num [Real.holderConjugate_iff])
    (f := fun x => X x ^ (3/4:ℝ)) (g := fun x => Y x ^ (3/4:ℝ))
    (hx.pow_const _).aemeasurable (hy.pow_const _).aemeasurable
  simpa only [Pi.mul_apply,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),
    ← ENNReal.rpow_mul,show (3/4:ℝ)*7 = 21/4 by norm_num,
    show (3/4:ℝ)*(7/6) = 7/8 by norm_num,show (1:ℝ)/(7/6) = 6/7 by norm_num] using h

end Radius
end DiskDet.TripleAction.Strip
