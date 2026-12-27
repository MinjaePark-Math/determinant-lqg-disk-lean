import DiskDet.StripMovingStable
import DiskDet.StripMovingSupportLaw

/-! The mass and normalized boundary measure of a transported record. -/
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

local notation "Cht" => NearCritical.Chart
open Rechart

def radiant (x : V) := Palm.unitChart ha.1 ha.2 x

def size (p : V × ℝ) := scale a * (Palm.stretch a p.2 * sub_inserted ha.1 ha.2 p.1 univ)

def Good (x : V) := Palm.regularSample x ∧ 0 < sub_inserted ha.1 ha.2 x univ ∧
  sub_inserted ha.1 ha.2 x univ ≠ ∞ ∧
  (sub_unit ha.1 ha.2 x).toMeasure =
    DiskDet.Boundary.unitPerimeter (sub_inserted ha.1 ha.2 x) ∧
  NoAtoms (radiant ha x).2.toMeasure

theorem good : ∀ᵐ x ∂Pstd, Good ha x := by
  have hu := sub_unit_eq ha.1 ha.2
  have hd := Palm.chart_diffuse ha.1 ha.2
  rw [Palm.radialChart,ProbabilityMeasure.coe_mk] at hd
  have hv := ae_of_ae_map (Palm.unitChart_meas ha.1 ha.2).aemeasurable hd
  rw [sub_tilt_equivalent ha.1 ha.2] at hu hv
  filter_upwards [Palm.regularSample_ae,sub_finite_positive ha.1 ha.2,hu,hv] with x hx hm he hf
  exact ⟨hx,hm.1,hm.2.1.ne,he,hf⟩

theorem size_good {p : V × ℝ} (hp : Good ha p.1) : 0 < size ha p ∧ size ha p ≠ ∞ :=
  ⟨positive_product (scale_good ha.2).1
    (positive_product (ENNReal.ofReal_pos.mpr (exp_pos _)) hp.2.1),
    ENNReal.mul_ne_top (scale_good ha.2).2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.2.2.1)⟩

theorem size_length (g : Triple) {p : V × ℝ} (hp : Good ha p.1) :
    clip (localLength a (mappedRecord ha g p).2) =
      dilate (size ha p).toNNReal (push target g (Rechart.lengthOf (radiant ha p.1))) := by
  have hf : localLength a (mappedRecord ha g p).2 univ < ∞ := by
    rw [read_mass _ _ MeasurableSet.univ,preimage_univ,mapped_mass]
    exact lt_top_iff_ne_top.mpr (size_good ha hp).2
  apply Palm.length_injective
  rw [length_dilate,push_length,show Rechart.lengthOf (radiant ha p.1) =
    asPerimeter (Palm.asRim (sub_unit ha.1 ha.2 p.1)) from rfl,
    Palm.rim_length,hp.2.2.2.1,DiskDet.Boundary.unitPerimeter,
    Measure.map_smul,ENNReal.coe_toNNReal (size_good ha hp).2]
  change (finite (clip _)).toMeasure.map rim = _
  rw [clip_spec hf,localLength,Measure.map_smul,Measure.map_map rim.continuous.measurable
    rim.symm.continuous.measurable,show rim ∘ rim.symm = id from funext rim.apply_symm_apply,
    Measure.map_id,mappedRecord,size,smul_smul,smul_smul,mul_assoc,mul_assoc,
    ENNReal.mul_inv_cancel hp.2.1.ne' hp.2.2.1,mul_one]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
