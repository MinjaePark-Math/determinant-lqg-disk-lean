import DiskDet.StripMovingDensity

/-! Horizontal equivariance of the full unnormalized disk boundary measure, before any mass truncation. -/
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

open Original

theorem transport (μ : Measure B) {T : B → B} (hT : Measurable T)
    (hR : ∀ u, regular (T u) ↔ regular u)
    {k : ℝ≥0∞} (hk : k ≠ ∞) {w f h : B → ℝ≥0∞} (hw : Measurable w) (hf : Measurable f)
    (he : ∀ u, regular u → k * (w (T u) * f (T u)) = h u) :
    ((k • (μ.map T).withDensity w).withDensity f).restrict {u | regular u} =
      ((μ.withDensity h).restrict {u | regular u}).map T := by
  have hr : MeasurableSet {u | regular u} := ends_finite.measurableSet.of_compl
  have hs : T ⁻¹' {u | regular u} = {u | regular u} := Set.ext hR
  have hm : Measurable (k • (w * f)) := (measurable_const (a := k)).mul (hw.mul hf)
  rw [withDensity_smul_measure,← withDensity_mul _ hw hf,← withDensity_smul' _ _ hk,
    map_density_comp _ hT hm,Measure.restrict_map hT hr,hs]
  congr 1
  ext E hE
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE,withDensity_apply _ (hE.inter hr),
    withDensity_apply _ (hE.inter hr)]
  exact lintegral_congr_ae ((ae_restrict_mem (hE.inter hr)).mono fun u hu => he u hu.2)

theorem direct_length (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource, ∀ g : Motion,
    directLength A a (low ha) (move A (dilation b) ω) (along b g) =
      (directLength A a (low ha) ω g).map (TripleAction.circle (image t b) t) := by
  filter_upwards [on_base A ha t b,density_change A t a b] with ω h₁ h₂ g
  change ((baseLength ha (move A (dilation b) ω)).withDensity
    (densityAt A a (move A (dilation b) ω) (along b g))).restrict {u | regular u} = _
  rw [h₁]
  exact transport _ (continuous_circle _ _).measurable (regular_iff t b) ENNReal.ofReal_ne_top
    ((multiplier_meas a t _).comp rim.continuous.measurable)
    (density_measurable A a _ _) (h₂ g)

theorem measure_move (t : Triple) (b : ℝ) : ∀ᵐ ω ∂freeSource, ∀ g : Motion,
    length a (Reconstruct.lateral A ha (move A (dilation b) ω),along b g) =
      (length a (Reconstruct.lateral A ha ω,g)).map (TripleAction.circle (image t b) t) := by
  filter_upwards [direct_length A ha t b] with ω h g
  have he := h g
  rw [Original.length_eq A ha.1,Original.length_eq A ha.1] at he
  exact he

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
