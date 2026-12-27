import DiskDet.StripCayley

/-! In the circle-mean convention the two poles have weight a at ±1.
The coefficient of the additive constant in the infinite measure is
Q − a. Both sides below are integrated against that same measure. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev Semicircle FunctionField ModeChange
namespace Radius

theorem drift_eq (a : ℝ) : drift a = boundaryCharge a - a := by
  unfold drift boundaryCharge
  ring

theorem circle_zero (A : SmoothBasis) :
    HalfPlane.GaussianPair freeSource (diskSample A) (fun _ => 0) 0 0 := by
  intro L
  obtain ⟨U,hU⟩ := pin_pair A 0 one_pos L
  refine ⟨U,fun t s => ?_⟩
  obtain ⟨v,hv,he⟩ := hU t 0
  exact ⟨v,by simpa using hv, by simpa using he⟩

theorem circle_scale (A : SmoothBasis) {q : ℝ} (hq : 0 < q) :
    (freeSource.prod (FullField.constantMeasure q)).map
      (fun z : FreeSample × ℝ => q⁻¹ • (diskSample A z.1 + z.2 • oneImage)) =
      ENNReal.ofReal q • diskLaw A q q := by
  have hh := HalfPlane.liouville_normalization hq (by norm_num : (0:ℝ) = -2*0)
    (sum_centeredLaw A).measurable measurable_const (circle_zero A)
    (bulk A.e) harmonicImage oneImage (scaled_disk_sample A hq)
  simpa only [zero_smul,add_zero] using hh

def twoPoles (A : SmoothBasis) (a : ℝ) (z : FreeSample × ℝ) :=
  localCode (diskSample A z.1 + z.2 • oneImage) + a • J

theorem twoPoles_meas (A : SmoothBasis) (a : ℝ) : Measurable (twoPoles A a) :=
  (measurable_localCode.comp (((sum_centeredLaw A).measurable.comp measurable_fst).add
    (measurable_snd.smul measurable_const))).add measurable_const

theorem twoPoles_test (A : SmoothBasis) (a : ℝ) (z : FreeSample × ℝ) (t : Test) :
    localRead t (twoPoles A a z) =
      readTest t (diskSample A z.1 + z.2 • oneImage) +
        a * ∫ w in D, (Real.log 2 - Real.log ‖1+w‖ - Real.log ‖1-w‖) * t.val w := by
  rw [twoPoles,map_add,localRead_code,map_smul,smul_eq_mul,J_test]
  rfl

theorem two_pole_law (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) :
    (freeSource.prod (FullField.constantMeasure (boundaryCharge a - a))).map (freeStrip A a) =
      (freeSource.prod (FullField.constantMeasure (boundaryCharge a - a))).map (twoPoles A a) := by
  have hp := drift_pos ha
  have hu : Measurable (fun z : FreeSample × ℝ =>
      (drift a)⁻¹ • (diskSample A z.1 + z.2 • oneImage)) :=
    measurable_const.smul (((sum_centeredLaw A).measurable.comp measurable_fst).add
      (measurable_snd.smul measurable_const))
  have hw : Measurable (withPoles a) :=
    (measurable_const.smul measurable_localCode).add measurable_const
  rw [← drift_eq,freeStrip_law A ha,← Measure.map_smul,← circle_scale A hp,Measure.map_map hw hu]
  apply Measure.map_congr
  refine ae_of_all _ fun z => ?_
  dsimp only [Function.comp_apply,twoPoles,withPoles]
  rw [map_smul,smul_inv_smul₀ hp.ne']

end Radius
end DiskDet.TripleAction.Strip
