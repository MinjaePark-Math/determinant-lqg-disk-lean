import DiskDet.StripMovingCircle

/-! Base length transport on the perimeter space and invariance of the two deleted ends. -/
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

def baseLength (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  ((low ha).value ω).toMeasure.map rim.symm

theorem on_base (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource,
    baseLength ha (move A (dilation b) ω) =
      Palm.stretch a (-(dilation b).scalar ω.2) •
        (((baseLength ha ω).map (TripleAction.circle (image t b) t)).withDensity
          (multiplier a t (image t b) ∘ rim)) := by
  filter_upwards [harmonic_length A ha t b] with ω h
  let K := criticalScale a * Semicircle.stretch a 0
  have hb (x : Ω) : baseLength ha x =
      (K : ℝ≥0∞) • ((radialCircle ha x).toMeasure.map rim.symm) := by
    change (criticalScale a • Semicircle.stretch a 0 • radialCircle ha x).toMeasure.map _ = _
    rw [← mul_smul,FiniteMeasure.toMeasure_smul,Measure.map_smul]
    rfl
  let g := image t b
  let k := Palm.stretch a (-(dilation b).scalar ω.2)
  let μ := (radialCircle ha ω).toMeasure
  have hm := (continuous_circle g t).measurable
  have hr := rim.symm.continuous.measurable
  have hd : Measurable (multiplier a t g ∘ rim) :=
    (multiplier_meas a t g).comp rim.continuous.measurable
  have he : (μ.map (TripleAction.edge g t)).map rim.symm =
      (μ.map rim.symm).map (TripleAction.circle g t) := by
    rw [Measure.map_map hr (edge_meas _ _),Measure.map_map hm hr]
    rfl
  rw [hb,hb,h,Measure.map_smul,Measure.map_smul,withDensity_smul_measure,
    smul_comm (K:ℝ≥0∞),← he,map_density_comp _ hr hd]
  rfl

theorem regular_iff (t : Triple) (b : ℝ) (u : B) :
    regular (TripleAction.circle (image t b) t u) ↔ regular u := by
  let g := image t b
  let v := TripleAction.circle g t u
  have hu : ‖u.val‖ ≤ 1 := (rim u).property.le
  have hv : ‖v.val‖ ≤ 1 := (rim v).property.le
  have he : normalize t g v.val = u.val := normalize_inverse g t hu
  have hx (z : ℂ) (hz : z = 1 ∨ z = -1) : v.val = z ↔ u.val = z := by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [← he,h]; exact fixes t b z hz
    apply chart_inj t g hv (show ‖z‖ ≤ 1 by rcases hz with rfl|rfl <;> simp)
    rw [he,h,show normalize t g z = z from fixes t b z hz]
  change regular v ↔ regular u
  have hp := hx (-1) (Or.inr rfl)
  have hn := hx 1 (Or.inl rfl)
  have hs (z : ℂ) : 1 + z ≠ 0 ↔ z ≠ -1 := by rw [add_comm,ne_eq,add_eq_zero_iff_eq_neg]
  have ht (z : ℂ) : 1 - z ≠ 0 ↔ z ≠ 1 := by rw [sub_ne_zero,ne_comm]
  simp only [regular,hs,ht,ne_eq,hp,hn]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
