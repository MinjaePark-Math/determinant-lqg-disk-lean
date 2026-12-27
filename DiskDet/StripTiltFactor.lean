import DiskDet.StripTiltEvent

/-! Independence from a Gaussian direction by uniqueness of Laplace transforms. -/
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
variable {A : SmoothBasis} {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

namespace Direction
variable (L : Direction A)

theorem restricted {E : Set Ω} (he : MeasurableSet E)
    (hi : ∀ u, (L.law u) E = freeSource E) :
    (freeSource.restrict E).map L.Y = (freeSource E • freeSource).map L.Y := by
  letI : IsFiniteMeasure (freeSource E • freeSource) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact measure_lt_top _ _⟩
  have hz : freeSource.restrict E = 0 ↔ freeSource E • freeSource = 0 := by
    rw [Measure.restrict_eq_zero]
    refine ⟨fun h => by rw [h,zero_smul],fun h => ?_⟩
    have h' := congrArg (fun μ : Measure Ω => μ univ) h
    simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using h'
  have hd : integrableExpSet L.Y (freeSource.restrict E) = univ :=
    Set.eq_univ_of_forall fun u => (L.exp_integrable u).restrict
  apply Measure.ext_of_complexMGF_eq L.hm.aemeasurable L.hm.aemeasurable
  funext z
  exact eqOn_complexMGF_of_mgf' (L.restricted_mgf he hi) hz (show z ∈
    {w : ℂ | w.re ∈ _root_.interior (integrableExpSet L.Y (freeSource.restrict E))} by simp [hd])

theorem event {F : Ω → W} (hm : Measurable F)
    (hi : ∀ u, (L.law u).map F = freeSource.map F) {V : Set W} (hv : MeasurableSet V) (u : ℝ) :
    (L.law u) (F ⁻¹' V) = freeSource (F ⁻¹' V) := by
  rw [← Measure.map_apply hm hv,hi,Measure.map_apply hm hv]

theorem independent {F : Ω → W} (hm : Measurable F)
    (hi : ∀ u, (L.law u).map F = freeSource.map F) : IndepFun L.Y F freeSource := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  have h := congrArg (fun μ : Measure ℝ => μ U) (L.restricted (hm hv) (L.event hm hi hv))
  simp only [Measure.map_apply L.hm hu,Measure.restrict_apply (L.hm hu),
    Measure.smul_apply,smul_eq_mul] at h
  exact h.trans (mul_comm _ _)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
