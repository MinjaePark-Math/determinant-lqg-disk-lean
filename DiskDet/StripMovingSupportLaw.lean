import DiskDet.StripMovingSupport
import DiskDet.StripMovingForm

/-! Transport of harmonic support through the ordered triple. -/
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

theorem stripOut_twice (p : Record) (d : ℝ) :
    stripOut a (Palm.move a d (twice a left right p)).1 = fun i => p.1 i + d := by
  funext i
  let z := Palm.rays i
  change p.1 i + a/2 * HarmonicKernel.K z (ray 1 right) + a/2 * HarmonicKernel.K z (ray 1 left) +
    d - a * (Radius.jac z - log 2) = _
  rw [Palm.boundary_K,Palm.boundary_K,Radius.jac]
  change _ + a/2 * (-2 * log ‖z-1‖) + a/2 * (-2 * log ‖z-(-1)‖) + _ - _ = _
  rw [sub_neg_eq_add,add_comm z (1:ℂ),norm_sub_rev z (1:ℂ)]
  ring

include ha in
theorem support_carried : ∀ᵐ u ∂mCircle, ∀ᵐ p ∂Palm.source (Palm.charge a),
    stripOut a (Palm.view a (ordered left right u) p) ∈ admissibleReads := by
  have hn (v : U) : ∀ᵐ u ∂mCircle, v ≠ u := by simp [ae_iff]
  filter_upwards [third_support ha,hn left,hn right] with u hu h₁ h₂
  have hd : distinct (left,right,u) := ⟨ends_ne,h₁,h₂⟩
  let g := ordered left right u
  let S := stripOut a ⁻¹' admissibleReads
  have hm : MeasurableSet S := admissible_meas.preimage (stripOut_meas a)
  have he : ∀ᵐ p ∂Palm.source (Palm.charge a),
      Palm.readings a g Palm.rays p ∈ S := by
    have hi : ∀ᵐ p ∂Palm.source (Palm.charge a),
        (Palm.push a u (Palm.record ha.1 ha.2 p.1)).1 ∈ admissibleReads :=
      Measure.quasiMeasurePreserving_fst.ae hu
    filter_upwards [hi] with p hp
    have h : Palm.insertedAt ha.1 ha.2 g p.1 =
        twice a left right (Palm.push a u (Palm.record ha.1 ha.2 p.1)) :=
      Palm.sorted_push target hd a _
    change stripOut a _ ∈ admissibleReads
    rw [Palm.readings_at ha.1 ha.2,h,stripOut_twice]
    exact admissible_add hp _
  have ht := (ae_map_iff (Palm.readings_meas a g Palm.rays).aemeasurable hm).mpr he
  have hc : ∀ᵐ v ∂(Palm.source (Palm.charge a)).map (Palm.carried a g target Palm.rays), v ∈ S := by
    rw [Palm.carried_law a g target Palm.rays_lt Palm.rays_zero]
    exact Measure.smul_absolutelyContinuous.ae_le ht
  exact ae_of_ae_map (Palm.carried_meas _ _ _ _).aemeasurable hc

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
