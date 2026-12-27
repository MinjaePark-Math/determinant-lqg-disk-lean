import DiskDet.StripMovingThirdMark

/-! The joint law after adding one mark and integrating out the additive constant. -/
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

namespace Fixed
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

def markIntegral (a : ℝ) (F : U × Record → ℝ≥0∞) (v : U × Record) :=
  ∫⁻ d, F (v.1,Palm.move a d v.2) ∂constantMeasure (Palm.charge a)

theorem markIntegral_meas (a : ℝ) {F : U × Record → ℝ≥0∞} (hf : Measurable F) :
    Measurable (markIntegral a F) := by
  have hm : Measurable (fun p : (U × Record) × ℝ => F (p.1.1,Palm.move a p.2 p.1.2)) :=
    hf.comp (measurable_fst.fst.prodMk ((Palm.move_meas a).comp
      (measurable_fst.snd.prodMk measurable_snd)))
  exact hm.lintegral_prod_right'

theorem marked_law {w z : U} (hne : w ≠ z) {F : U × Record → ℝ≥0∞} (hf : Measurable F) :
    Palm.factor a w z * (∫⁻ x, ∫⁻ u, markIntegral a F (u,twice a w z (Palm.record ha.1 ha.2 x))
      ∂(twice a w z (Palm.record ha.1 ha.2 x)).2 ∂Pstd) =
    ∫⁻ u, Palm.coefficient a * (Palm.volumeFactor (ordered w z u) * ∫⁻ p,
      F (u,mappedRecord ha (ordered w z u) p) ∂Palm.source (Palm.charge a)) ∂mCircle := by
  refine (third_mark ha hne (markIntegral_meas a hf)).trans ?_
  apply lintegral_congr
  intro u
  let g := ordered w z u
  have hu : Measurable (fun v => F (u,v)) := hf.comp measurable_prodMk_left
  refine Eq.trans ?_ (fixed_triple ha g hu)
  have hm : Measurable (fun p : V × ℝ => F (u,Palm.move a p.2 (Palm.insertedAt ha.1 ha.2 g p.1))) :=
    hu.comp ((Palm.move_meas a).comp (((Palm.insertedAt_meas ha.1 ha.2 g).comp
      measurable_fst).prodMk measurable_snd))
  rw [Palm.source,lintegral_prod _ hm.aemeasurable]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
