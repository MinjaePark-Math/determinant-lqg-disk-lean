import DiskDet.StripProfile
import DiskDet.UpperLiouville

/-! The unconditioned drifted free field, before the maximum is moved
to the origin. The infinite measure includes its additive constant.
The two logarithmic poles are kept as a local field. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev Semicircle FunctionField ModeChange
namespace Radius

def J : LocalDual := toLocal ⟨fun z => jac z.val,jac_cont⟩

def shift (a : ℝ) : LocalDual := toLocal
  ⟨fun z => boundaryCharge a * jac z.val - drift a * |time z.val|,
    (continuous_const.mul jac_cont).sub (continuous_const.mul clock_cont.abs)⟩

theorem J_test (t : Test) : localRead t J = ∫ z in D, jac z * t.val z := by
  rw [J,toLocal_read]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  rfl

theorem shift_identity (a : ℝ) :
    shift a = drift a • localCode cayleyDrift + a • J := by
  apply dual_ext
  intro t
  have hj : ContinuousOn jac D := continuousOn_iff_continuous_restrict.mpr jac_cont
  have hx := (Sobolev.Chart.test_integrable offset_continuous.continuousOn t).const_mul (drift a)
  have hy := (Sobolev.Chart.test_integrable hj t).const_mul a
  rw [shift,toLocal_read,map_add,map_smul,map_smul,localRead_code,cayleyDrift,read_plane,
    J_test,smul_eq_mul,smul_eq_mul,← integral_const_mul,← integral_const_mul,← integral_add hx hy]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [zeroExtend,dif_pos hz]
  change (boundaryCharge a * jac z - drift a * |time z|) * t.val z = _
  have he := double_insertion a ⟨z,hz⟩
  dsimp only at he
  rw [he]
  ring

theorem drift_pos {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) : 0 < drift a := by
  rw [drift,sub_pos,lt_div_iff₀ ha.1]
  nlinarith [ha.1,ha.2]

def withPoles (a : ℝ) (u : H0) : LocalDual :=
  drift a • localCode u + a • J

def freeStrip (A : SmoothBasis) (a : ℝ) (z : FreeSample × ℝ) : LocalDual :=
  localCode (Upper.pinField A z.1 + z.2 • oneImage) + shift a

theorem freeStrip_meas (A : SmoothBasis) (a : ℝ) : Measurable (freeStrip A a) :=
  (measurable_localCode.comp (((Upper.measurable_pinField A).comp measurable_fst).add
    (measurable_snd.smul measurable_const))).add measurable_const

theorem freeStrip_law (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) :
    (freeSource.prod (FullField.constantMeasure (drift a))).map (freeStrip A a) =
      ENNReal.ofReal (drift a) • (diskLaw A (drift a) (drift a)).map (withPoles a) := by
  have hp := drift_pos ha
  have hm : Measurable (fun z : FreeSample × ℝ =>
      (drift a)⁻¹ • (Upper.pinField A z.1 + z.2 • oneImage) + cayleyDrift) :=
    (measurable_const.smul (((Upper.measurable_pinField A).comp measurable_fst).add
      (measurable_snd.smul measurable_const))).add measurable_const
  have hw : Measurable (withPoles a) :=
    (measurable_const.smul measurable_localCode).add measurable_const
  rw [← Measure.map_smul,← DiameterGreen.cayley_law A hp]
  change _ = ((freeSource.prod (FullField.constantMeasure (drift a))).map
    (fun z : FreeSample × ℝ =>
      (drift a)⁻¹ • (Upper.pinField A z.1 + z.2 • oneImage) + cayleyDrift)).map (withPoles a)
  rw [Measure.map_map hw hm]
  apply Measure.map_congr
  refine ae_of_all _ fun z => ?_
  dsimp only [Function.comp_apply,freeStrip,withPoles]
  rw [map_add localCode ((drift a)⁻¹ • _) cayleyDrift,map_smul,smul_add,smul_inv_smul₀ hp.ne',
    shift_identity,add_assoc]

end Radius
end DiskDet.TripleAction.Strip
