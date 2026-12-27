import DiskDet.UpperPullback

/-! Infinite measure in upper-half-plane coordinates and the distributional
pullback in Lemma B.1. The law is on the cylinder σ-algebra of all compact
smooth tests. The zero mode is integrated against exp(-q c) dc. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


variable (B : SmoothBasis)

theorem measurable_pinField : Measurable (pinField B) := by
  have hm : Measurable (fun s => -fullMean B 0 1 s) :=
    (((Lp.stronglyMeasurable (bulkVector B 0 1)).measurable.comp measurable_fst).add
      ((Lp.stronglyMeasurable (meanVector 0 1)).measurable.comp measurable_snd)).neg
  exact (sum_centeredLaw B).measurable.add (hm.smul measurable_const)

theorem measurable_gff : Measurable (gff B) :=
  measurable_pi_lambda _ fun t => (readTest (lowerTest t)).measurable.comp (measurable_pinField B)

def upperLaw := freeSource.map (gff B)

def liouville (q : ℝ) :=
  ((upperLaw B).prod (FullField.constantMeasure q)).map
    (fun p : (TestH → ℝ) × ℝ => phi q p.1 p.2)

def diskReads (u : H0) (t : Test) := readTest t u

theorem measurable_diskReads : Measurable diskReads :=
  measurable_pi_lambda _ fun t => (readTest t).measurable

theorem measurable_phi (q : ℝ) :
    Measurable (fun p : (TestH → ℝ) × ℝ => phi q p.1 p.2) :=
  measurable_pi_lambda _ fun t =>
    (((measurable_pi_apply t).comp measurable_fst).sub measurable_const).add
      (measurable_snd.mul measurable_const)

theorem measurable_pull (q : ℝ) : Measurable (pull q) :=
  measurable_pi_lambda _ fun t => by
    unfold pull
    exact ((measurable_pi_apply (liftTest t)).div measurable_const).add measurable_const

theorem joint (q : ℝ) :
    (upperLaw B).prod (FullField.constantMeasure q) =
      (freeSource.prod (FullField.constantMeasure q)).map (Prod.map (gff B) id) := by
  have hi := Measure.map_prod_map freeSource (FullField.constantMeasure q)
    (measurable_gff B) measurable_id
  rw [Measure.map_id] at hi
  exact hi

theorem pull_law {q : ℝ} (hq : 0 < q) :
    (liouville B q).map (pull q) =
      ENNReal.ofReal q • (diskLaw B q q).map diskReads := by
  have hm : Measurable (fun z : FreeSample × ℝ =>
      q⁻¹ • (pinField B z.1 + z.2 • oneImage) + cayleyDrift) :=
    (measurable_const.smul (((measurable_pinField B).comp measurable_fst).add
      (measurable_snd.smul measurable_const))).add measurable_const
  rw [liouville,Measure.map_map (measurable_pull q) (measurable_phi q),joint,
    Measure.map_map ((measurable_pull q).comp (measurable_phi q))
      ((measurable_gff B).prodMap measurable_id),← Measure.map_smul,
    ← DiameterGreen.cayley_law B hq]
  change _ = ((freeSource.prod (FullField.constantMeasure q)).map
    (fun z : FreeSample × ℝ =>
      q⁻¹ • (pinField B z.1 + z.2 • oneImage) + cayleyDrift)).map diskReads
  rw [Measure.map_map measurable_diskReads hm]
  exact congrArg (fun F => (freeSource.prod (FullField.constantMeasure q)).map F)
    (funext fun z => funext fun t => pull_eval B hq z.1 z.2 t)

end DiskDet.Upper
