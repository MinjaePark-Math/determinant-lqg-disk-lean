import DiskDet.StripMovingDecode

/-! Joint field readings and boundary measures at deterministic insertion points. -/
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

def mappedRecord (g : Triple) (p : V × ℝ) : Record :=
  (Palm.view a g p, Palm.stretch a p.2 •
    (sub_inserted ha.1 ha.2 p.1).map (TripleAction.edge target g))

theorem fixed_triple (g : Triple) {F : Record → ℝ≥0∞} (hf : Measurable F) :
    Palm.density a g * (∫⁻ p, F (Palm.move a p.2 (Palm.insertedAt ha.1 ha.2 g p.1))
      ∂Palm.source (Palm.charge a)) =
    Palm.coefficient a * (Palm.volumeFactor g * (∫⁻ p, F (mappedRecord ha g p)
      ∂Palm.source (Palm.charge a))) := by
  let G : Triple × V → ℝ≥0∞ := fun v => F (v.2,readMarks ha g v.2)
  have hm : Measurable G := hf.comp (measurable_snd.prodMk
    ((readMarks_meas ha g).comp measurable_snd))
  calc
    _ = Palm.testAt a G g := by
      apply congrArg (Palm.density a g * ·)
      apply lintegral_congr_ae
      have h : ∀ᵐ p ∂Palm.source (Palm.charge a), ∀ d : ℝ,
          readMarks ha g (Palm.readings a g Palm.rays (p.1,d)) =
            Palm.stretch a d • (Palm.insertedAt ha.1 ha.2 g p.1).2 :=
        Measure.quasiMeasurePreserving_fst.ae (readMarks_direct ha g)
      filter_upwards [h] with p hp
      change _ = F (Palm.readings a g Palm.rays p,readMarks ha g (Palm.readings a g Palm.rays p))
      rw [hp p.2,Palm.readings_at ha.1 ha.2]
      rfl
    _ = _ := by
      rw [Palm.test_image ha.1 g hm]
      refine congrArg (Palm.coefficient a * ·) (congrArg (Palm.volumeFactor g * ·) ?_)
      apply lintegral_congr_ae
      have h : ∀ᵐ p ∂Palm.source (Palm.charge a), ∀ d : ℝ,
          readMarks ha g (Palm.view a g (p.1,d)) =
            Palm.stretch a d • (sub_inserted ha.1 ha.2 p.1).map (TripleAction.edge target g) :=
        Measure.quasiMeasurePreserving_fst.ae (readMarks_carried ha g)
      filter_upwards [h] with p hp
      change F (Palm.view a g p,readMarks ha g (Palm.view a g p)) = _
      rw [hp p.2]
      rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
