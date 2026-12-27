import DiskDet.StripAnchor

/-! Horizontal translation invariance with the additive constant retained. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

open FullField TripleAction
local notation "Ω" => FreeSample

def realize (d : ℝ) (z : Motion × ℝ) : Motion where
  toFun t := z.1 t - d*|t| + z.2
  continuous_toFun := (z.1.continuous.sub (continuous_const.mul continuous_id.abs)).add continuous_const

def along (b : ℝ) (f : Motion) : Motion where
  toFun t := f (t+b)
  continuous_toFun := f.continuous.comp (continuous_id.add continuous_const)

theorem along_meas (b : ℝ) : Measurable (along b) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ (fun i => (continuous_eval_const ((i:ℝ)+b)).measurable)

theorem realize_meas (d : ℝ) : Measurable (realize d) := by
  apply eval_embed.measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun i =>
    (((continuous_eval_const (i:ℝ)).measurable.comp measurable_fst).sub measurable_const).add
      measurable_snd

def radialMeasure (d : ℝ) :=
  ((freeSource.map (path A)).prod (constantMeasure d)).map (realize d)

def absolutePath (d : ℝ) (z : Ω × ℝ) := realize d (path A z.1,z.2)

theorem absolute_meas (d : ℝ) : Measurable (absolutePath A d) :=
  (realize_meas d).comp ((path_meas A).prodMap measurable_id)

theorem absolute_law (d : ℝ) :
    (freeSource.prod (constantMeasure d)).map (absolutePath A d) = radialMeasure A d := by
  have he := Measure.map_prod_map freeSource (constantMeasure d) (path_meas A) measurable_id
  rw [Measure.map_id] at he
  rw [radialMeasure,he,Measure.map_map (realize_meas d) ((path_meas A).prodMap measurable_id)]
  rfl

theorem anchor_path (b d : ℝ) :
    (along b ∘ absolutePath A d) =ᵐ[freeSource.prod (constantMeasure d)]
      (realize d ∘ anchored A b d) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (modification A b)] with z hz
  apply ContinuousMap.ext
  intro t
  change path A z.1 b = radial A b z.1 at hz
  simp only [Function.comp_apply,along,absolutePath,realize,anchored,recut,moved,ramp,
    ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,hz,
    sub_zero,abs_zero,sub_self,add_sub_cancel_right]
  ring

theorem radial_stationary (b d : ℝ) :
    (radialMeasure A d).map (along b) = radialMeasure A d := by
  rw [← absolute_law,Measure.map_map (along_meas b) (absolute_meas A d),
    Measure.map_congr (anchor_path A b d),← Measure.map_map (realize_meas d) (anchored_meas A b d),
    anchored_law,absolute_law]
  rfl

end DiskDet.DiameterGreen.Grid
