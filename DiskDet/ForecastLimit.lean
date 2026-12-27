import DiskDet.ForecastTarget
import DiskDet.TailTransfer

/-! # Joint convergence of the predicted field and boundary probability -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Forecast

open SequenceLaw RecoveredModes
open scoped ProbabilityTheory

open ThreePoint

variable (B : SmoothBasis) (L : ℝ≥0) {a b : Charges} {ζ : ℂ}
    (ha : a.β ∈ Ioo (0:ℝ) 2) (hb : b.β ∈ Ioo (0:ℝ) 2)

def revise (i : ℕ × ℕ) : Sample → Output :=
  Function.uncurry (amend hb L i.2) ∘ fun z : Sample => ((head i.1 i.2 z).2,centeredSample B z)

theorem revise_meas (i : ℕ × ℕ) : Measurable (revise B L hb i) :=
  (amend_meas hb L i.2).comp ((measurable_head i.1 i.2).snd.prodMk (measurable_centeredSample B))

theorem joint_limit (hζ : IsPrimitiveRoot ζ 3)
    (hra : a.r = boundaryCharge a.β) (hrb : b.r = boundaryCharge b.β) :
    let d := radial_admissible ha hra hζ
    let e := radial_admissible hb hrb hζ
    let U := tilted (diskData B d) (diskData B e) ζ
    let Q := sampleLaw b.q (radialRecord hb).toMeasure
    ∃ laws : ℕ × ℕ → ProbabilityMeasure Output,
      (∀ i, (laws i).toMeasure = (U i).map (revise B L hb i)) ∧
      Tendsto laws atTop (𝓝 (ProjectionLimit.asProbability (Q.map (ideal hb L B))
        (Measure.isProbabilityMeasure_map (ideal_meas hb L B).aemeasurable))) := by
  intro d e U Q
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI hUE (i) : IsProbabilityMeasure (U i) := (match_blocks B d e i).1
  let V (i : ℕ × ℕ) := fromBlock hb L B i ∘ head i.1 i.2
  have hv (i) : Measurable (V i) := (fromBlock_meas _ _ _ i).comp (measurable_head _ _)
  refine ⟨fun i => ProjectionLimit.asProbability ((U i).map (revise B L hb i))
    (Measure.isProbabilityMeasure_map (revise_meas B L hb i).aemeasurable),fun _ => rfl,?_⟩
  apply ProjectionLimit.varying U Q (revise_meas B L hb) (ideal_meas hb L B) hv hv
  · intro i
    unfold V
    rw [← Measure.map_map (fromBlock_meas hb L B i) (measurable_head _ _),
      ← Measure.map_map (fromBlock_meas hb L B i) (measurable_head _ _)]
    exact congrArg (Measure.map (fromBlock hb L B i)) (match_blocks B d e i).2
  · intro r hr
    have he (i) (z : Sample) : dist (V i z) (revise B L hb i z) =
        dist (evalBlock B (head i.1 i.2 z)) (centeredSample B z) := by
      simp only [V,Function.comp_apply,fromBlock,revise,Function.uncurry,amend,Prod.dist_eq,
        dist_self,dist_add_right,max_eq_left dist_nonneg]
    simp_rw [he]
    exact source_error B d e r hr
  · exact WeakCompactness.tail Q hv (ideal_meas hb L B) (target_limit L B hb hrb)

end Forecast

end DiskDet.Sobolev.Change

