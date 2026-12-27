import DiskDet.StripWindows
import DiskDet.StripProbability

/-! Joint convergence with an arbitrary coupled field, starting with
local convergence on each bounded strip window. -/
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

namespace Bands
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
local notation "FM" => FiniteMeasure BoundaryPoint

variable {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℕ → Bands S T BoundaryPoint} {b : Bands S T BoundaryPoint} {c : ℕ → ℝ} {M : ℝ≥0∞}

theorem full_length (hM : M ≠ ∞) (hc : ∀ n, 1 ≤ c n) (he : ∀ n, (D n).Estimate P Q M)
    (hb : ∀ᵐ x ∂P.prod Q, IsFiniteMeasure (b.tail 2 0 x))
    (hw : ∀ N, InProbability (P.prod Q) (fun n => (D n).window (c n) N) (b.window 2 N)) :
    InProbability (P.prod Q) (fun n => (D n).total (c n)) (b.total 2) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Perimeter
  intro u hu
  obtain ⟨r,v,hr,hv,hw'⟩ := diagonal
    (f := fun k n => (D n).window (c n) k) (g := b.window 2)
    (fun k n => ((D n).window_meas (c n) k).aestronglyMeasurable) hw
    (hb.mono fun _ hx => b.window_limit 2 hx) u hu
  let d := fun i => D (u (v i))
  let e := fun i => c (u (v i))
  let F := fun i x => (d i).tail (e i) (r i) x univ
  have hf (i) : Measurable (F i) :=
    (Measure.measurable_coe MeasurableSet.univ).comp ((d i).tail_meas _ _)
  have ht (i) := (d i).tail_moment (e i) P Q (hc _) (he _) (r i)
  obtain ⟨w,hw₁,ht'⟩ := small_tails (P := P.prod Q) hM hf r hr ht
  have hfin := ae_all_iff.mpr (fun i => (d i).finite_ae (e i) P Q (hc _) (he _) hM)
  refine ⟨v ∘ w,hv.comp hw₁,?_⟩
  filter_upwards [hw',ht',hfin] with x hwin hx hx'
  have ho := outside_zero (D := d ∘ w) (c := e ∘ w) (N := r ∘ w) (x := x)
    (fun i => hx' (w i)) hx
  have hh : Tendsto (fun i => finite ((d (w i)).window (e (w i)) (r (w i)) x)) atTop
      (𝓝 (finite (b.total 2 x))) := hwin.comp hw₁.tendsto_atTop
  have hi := add_limit hh ho
  rw [add_zero] at hi
  exact hi.congr' (Eventually.of_forall fun i => (d (w i)).partition _ _ (hx' (w i)))

end Bands
end Radius
end DiskDet.TripleAction.Strip
