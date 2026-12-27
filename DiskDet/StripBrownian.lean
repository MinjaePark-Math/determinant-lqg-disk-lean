import DiskDet.StripModification
import DiskDet.StripApplication

/-! Realization of the free field's radial process in the space of continuous paths. -/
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

def conull := (full_set A).choose
theorem conull_meas : MeasurableSet (conull A) := (full_set A).choose_spec.1
theorem conull_ae : ∀ᵐ x ∂freeSource, x ∈ conull A := (full_set A).choose_spec.2.1
theorem conull_good {x : FreeSample} (hx : x ∈ conull A) : GoodPath A x :=
  (full_set A).choose_spec.2.2 x hx

def path (x : FreeSample) : Motion where
  toFun := (conull A).indicator (fun y => limit A y) x
  continuous_toFun := by
    by_cases h : x ∈ conull A
    · rw [indicator_of_mem h]
      exact (conull_good A h).cont
    rw [indicator_of_notMem h]
    exact continuous_const

theorem eval_meas (t : ℝ) : Measurable (fun x => path A x t) := by
  let f := fun n => (conull A).indicator (fun x => sample A x n t)
  have hm (n) : Measurable (f n) := (radial_meas A _).indicator (conull_meas A)
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ?_)
  intro x
  change Tendsto (fun n => f n x) atTop (𝓝 (((conull A).indicator (fun y => limit A y) x) t))
  by_cases hx : x ∈ conull A
  · simp only [f,indicator_of_mem hx]
    exact (conull_good A hx).tends t
  simp only [f,indicator_of_notMem hx,Pi.zero_apply]
  exact tendsto_const_nhds

theorem path_meas : Measurable (path A) := by
  let ev := fun f : Motion => fun q : ℚ => f (q:ℝ)
  have he : MeasurableEmbedding ev := by
    apply Continuous.measurableEmbedding (continuous_pi fun _ => continuous_eval_const _)
    intro f g h
    exact ContinuousMap.ext (congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h))
  exact he.measurable_comp_iff.mp (measurable_pi_lambda _ (fun q => eval_meas A (q:ℝ)))

theorem modification (t : ℝ) : (fun x => path A x t) =ᵐ[freeSource] radial A t := by
  filter_upwards [conull_ae A,fixed_ae A t] with x hx he
  change ((conull A).indicator (fun y => limit A y) x) t = _
  rw [indicator_of_mem hx,he]

def projection : Projection := ⟨A,path A,path_meas A⟩

theorem path_law (t : ℝ) : MeasurePreserving (fun x => path A x t) freeSource
    (gaussianReal 0 (2 * |t|.toNNReal)) :=
  ⟨eval_meas A t,(Measure.map_congr (modification A t)).trans (radial_law A t).map_eq⟩

theorem path_increment (t s : ℝ) :
    MeasurePreserving (fun x => path A x t - path A x s) freeSource
      (gaussianReal 0 (2 * |t-s|.toNNReal)) :=
  ⟨(eval_meas A t).sub (eval_meas A s),
    (Measure.map_congr ((modification A t).sub (modification A s))).trans
      (increment_law A t s).map_eq⟩

theorem path_independent {ι : Type*} [Fintype ι] (s t : ι → ℝ) (h : ∀ i, s i ≤ t i)
    (hd : Pairwise (fun i j => t i ≤ s j ∨ t j ≤ s i)) :
    iIndepFun (fun i x => path A x (t i) - path A x (s i)) freeSource := by
  refine (independent_increments A s t h hd).congr ?_
  exact fun i => ((modification A _).sub (modification A _)).symm

end Grid
end DiskDet.DiameterGreen
