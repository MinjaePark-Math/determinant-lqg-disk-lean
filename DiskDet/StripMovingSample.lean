import DiskDet.StripOriginalChart

/-! One measure-preserving change of the two Gaussian samples for every disk chart. -/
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

def components (ω : Ω) := (freeBulk A ω,freeHarmonic ω)
def transformed (ω : Ω) := (c.dual (freeBulk A ω),c.centeredPull ω.2)
def restore (p : H0 × H0) : Ω := (coordinates A (p.1+p.2)).1
def move (ω : Ω) := restore A (transformed A c ω)

theorem restore_meas : Measurable (restore A) :=
  measurable_fst.comp ((measurable_coordinates A).comp (measurable_fst.add measurable_snd))

theorem components_meas : Measurable (components A) :=
  (freeBulk_law A).measurable.prodMk measurable_freeHarmonic

theorem transformed_meas : Measurable (transformed A c) :=
  (c.dual.continuous.measurable.comp (freeBulk_law A).measurable).prodMk
    (c.measurable_centeredPull.comp measurable_snd)

theorem harmonic_law : (Pstd).map c.centeredPull = (Pstd).map harmonicDistribution := by
  have he := c.corrected_law 0
  have hf : c.corrected 0 = c.centeredPull := by
    funext x
    rw [Sobolev.Chart.corrected,zero_smul,add_zero]
  rw [hf] at he
  simpa [Sobolev.Chart.tilted,HalfPlane.tilt,Function.comp_def] using he

theorem same : freeSource.map (transformed A c) = freeSource.map (components A) := by
  have hb : (Pstd).map (Readout.field id (bulk A.e)) = (gaussianLaw A.e).toMeasure := by
    change _ = (SequenceLaw.source 1).map _
    rw [TwoCharge.standard_source]
  change ((Pstd).prod Pstd).map (Prod.map (c.dual ∘ Readout.field id (bulk A.e))
    c.centeredPull) = ((Pstd).prod Pstd).map (Prod.map (Readout.field id (bulk A.e))
    harmonicDistribution)
  rw [← Measure.map_prod_map _ _ (c.dual.continuous.measurable.comp
      (Readout.measurable_field _ _)) c.measurable_centeredPull,
    ← Measure.map_prod_map _ _ (Readout.measurable_field _ _) measurable_harmonicDistribution,
    ← Measure.map_map c.dual.continuous.measurable (Readout.measurable_field _ _),hb,
    (c.bulk_invariant A).map_eq,harmonic_law]

theorem restore_ae : (restore A ∘ components A) =ᵐ[freeSource] id := by
  filter_upwards [Palm.MarkLimit.Block.whole_coordinates A] with ω h
  have he := h 0
  rw [zero_smul,add_zero] at he
  exact congrArg Prod.fst he

theorem preserving : MeasurePreserving (move A c) freeSource freeSource := by
  refine ⟨(restore_meas A).comp (transformed_meas A c),?_⟩
  change freeSource.map (restore A ∘ transformed A c) = _
  rw [← Measure.map_map (restore_meas A) (transformed_meas A c),same,
    Measure.map_map (restore_meas A) (components_meas A),Measure.map_congr (restore_ae A),
    Measure.map_id]

theorem move_ae : ∀ᵐ ω ∂freeSource,
    freeBulk A (move A c ω) = c.dual (freeBulk A ω) ∧
    freeHarmonic (move A c ω) = c.centeredPull ω.2 := by
  have hm : MeasurableSet {x | components A (restore A x) = x} :=
    isClosed_diagonal.measurableSet.preimage
      (((components_meas A).comp (restore_meas A)).prodMk measurable_id)
  have he : ∀ᵐ x ∂freeSource.map (transformed A c), components A (restore A x) = x := by
    rw [same]
    apply (ae_map_iff (components_meas A).aemeasurable hm).mpr
    exact (restore_ae A).mono fun _ e => congrArg (components A) e
  filter_upwards [ae_of_ae_map (transformed_meas A c).aemeasurable he] with ω h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
