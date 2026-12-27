import DiskDet.StripBrownian
import DiskDet.StripApplication

/-! Three independent copies give the common driving path in the strip construction. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open TripleAction.Strip.Radius
open TripleAction.Strip.Radius.Fixed
namespace Grid

variable (A : SmoothBasis)

abbrev TripleSample := FreeSample × FreeSample × FreeSample

def tripleLaw : Measure TripleSample := freeSource.prod (freeSource.prod freeSource)

instance : IsProbabilityMeasure tripleLaw := by unfold tripleLaw; infer_instance

def liftPath (x : TripleSample) : Trajectory :=
  (path A x.1).prodMk ((path A x.2.1).prodMk (path A x.2.2))

theorem lift_meas : Measurable (liftPath A) := by
  let ev := fun f : Trajectory => fun q : ℚ => f (q:ℝ)
  have he : MeasurableEmbedding ev := by
    apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
    intro f g h
    exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))
  apply he.measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro q
  have hh := eval_meas A (q:ℝ)
  exact (hh.comp measurable_fst).prodMk
    ((hh.comp measurable_snd.fst).prodMk (hh.comp measurable_snd.snd))

def driver : Measure Trajectory := tripleLaw.map (liftPath A)

instance : IsProbabilityMeasure (driver A) :=
  Measure.isProbabilityMeasure_map (lift_meas A).aemeasurable

theorem driver_law : Marginals (driver A) := by
  intro t
  have hm : Measurable (fun w : Trajectory => w t) := (continuous_eval_const _).measurable
  refine ⟨hm,?_⟩
  rw [driver,Measure.map_map hm (lift_meas A)]
  have h := path_law A t
  exact (h.prod (h.prod h)).map_eq

theorem driver_increments (s t : ℝ) :
    MeasurePreserving (fun w : Trajectory => w t - w s) (driver A)
      (law 0 (2*|t-s|.toNNReal)) := by
  have hm : Measurable (fun w : Trajectory => w t - w s) :=
    ((continuous_eval_const _).sub (continuous_eval_const _)).measurable
  refine ⟨hm,?_⟩
  rw [driver,Measure.map_map hm (lift_meas A)]
  have h := path_increment A t s
  exact (h.prod (h.prod h)).map_eq

structure StripActions (A : SmoothBasis) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 2) : Prop where
  reflect : (projection A).Reflected a (low ha)
  cover : Covered freeSource ((projection A).lateral a (low ha))

theorem comparison {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Ioo (0:ℝ) 2)
    (hn : ∀ n, 2-c n ≤ 1/128) (ht : Tendsto c atTop (𝓝 2))
    (h : ∀ n, StripActions A (c n) (hc n)) :
    (projection A).Symmetries (driver A) c :=
  ⟨driver_law A,hc,hn,ht,fun n => (h n).reflect,fun n => (h n).cover⟩

end Grid
end DiskDet.DiameterGreen
