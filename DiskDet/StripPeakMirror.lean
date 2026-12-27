import DiskDet.StripRecut
import DiskDet.StripPeakMass

/-! Reflection of the drifted path about the midpoint of the peak window. -/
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


def reverse (f : Motion) : Motion where
  toFun t := f (-t)
  continuous_toFun := f.continuous.comp continuous_neg

theorem reverse_meas : Measurable reverse := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i => (continuous_eval_const (-(i:ℝ))).measurable

theorem reversal_law :
    freeSource.map (path A) = freeSource.map (reverse ∘ path A) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hr := eval_embed.measurable.comp (path_meas A)
  have hs := eval_embed.measurable.comp (reverse_meas.comp (path_meas A))
  rw [Measure.map_map eval_embed.measurable (path_meas A),
    Measure.map_map eval_embed.measurable (reverse_meas.comp (path_meas A))]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => (freeSource.map (rationalEval ∘ reverse ∘ path A)).map (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hm : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hm hr,Measure.map_map hm hs]
  let t := fun i : J => (i.val:ℝ)
  let X := fun i => DiameterGreen.radial A (t i)
  let Y := fun i => DiameterGreen.radial A (-t i)
  have he : freeSource.map (fun ω i => X i ω) = freeSource.map (fun ω i => Y i ω) := by
    apply linear_law (X := X) (Y := Y) (fun _ => radial_meas A _) (fun _ => radial_meas A _)
      (fun _ => radial_memLp A _) (fun _ => radial_memLp A _)
      (fun _ => radial_linear A _) (fun _ => radial_linear A _)
    intro i j
    unfold X Y
    rw [radial_cov,radial_cov,abs_neg,abs_neg,neg_sub_neg,abs_sub_comm]
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [ae_all_iff.mpr fun i => modification A (t i)] with ω h
    funext i
    exact h i
  filter_upwards [ae_all_iff.mpr fun i => modification A (-t i)] with ω h
  funext i
  exact (h i).symm


def reflected (d : ℝ) := reverse ∘ recut 1 ∘ moved A 0 1 d

theorem reflected_meas (d : ℝ) : Measurable (reflected A d) :=
  reverse_meas.comp ((recut_meas 1).comp (moved_meas A 0 1 d))

def weightAtOne (d : ℝ) := HalfPlane.tilt d 2 ∘ radial A 1

theorem weightAtOne_meas (d : ℝ) : Measurable (weightAtOne A d) :=
  ((measurable_const.mul (radial_meas A 1)).sub measurable_const).exp.ennreal_ofReal

theorem reflected_law (d : ℝ) :
    (freeSource.withDensity (weightAtOne A d)).map (reflected A d) = freeSource.map (path A) := by
  have he : freeSource.withDensity (weightAtOne A d) =
      changeNoise (radial A 1 - radial A 0) d := by
    rw [changeNoise,increment_variance,sub_zero,abs_one,mul_one,
      show radial A 0 = 0 from sub_self _,sub_zero]
    rfl
  rw [he,reflected,← Measure.map_map reverse_meas ((recut_meas 1).comp (moved_meas A 0 1 d)),
    ← Measure.map_map (recut_meas 1) (moved_meas A 0 1 d),moved_law,
    Measure.map_map (recut_meas 1) (path_meas A),recut_law,
    Measure.map_map reverse_meas (path_meas A),← reversal_law]


end DiskDet.DiameterGreen.Grid
