import DiskDet.StripTiltSum
import DiskDet.StripRecut

/-! Independence from the continuous radial path. Rational evaluations determine its law. -/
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

def readings (A : SmoothBasis) (J : Finset ℚ) (i : J) := atTime A (i.val:ℝ)

def Stable (A : SmoothBasis) (F : Ω → W) : Prop :=
  ∀ (J : Finset ℚ) (c : J → ℝ) (u : ℝ),
    ((combo (readings A J) c).law u).map F = freeSource.map F

theorem path_restricted {F : Ω → W} (hm : Measurable F)
    (hi : Stable A F) {V : Set W} (hv : MeasurableSet V) :
    let E := F ⁻¹' V
    (freeSource.restrict E).map (path A) = (freeSource E • freeSource).map (path A) := by
  intro E
  letI : IsFiniteMeasure (freeSource E • freeSource) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact measure_lt_top _ _⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hr := eval_embed.measurable.comp (path_meas A)
  rw [Measure.map_map eval_embed.measurable (path_meas A),
      Measure.map_map eval_embed.measurable (path_meas A)]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => ((freeSource E • freeSource).map (rationalEval ∘ path A)).map
      (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hj : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hj hr,Measure.map_map hj hr]
  have h : J.restrict («π» := fun _ => ℝ) ∘ (rationalEval ∘ path A)
      =ᵐ[freeSource] observe (readings A J) := by
    filter_upwards [ae_all_iff.mpr (fun i : J => modification A (i.val:ℝ))] with ω hω
    exact funext hω
  have hi' := restricted_vector (readings A J) (hm hv) (fun c =>
    (combo (readings A J) c).event hm (hi J c) hv)
  refine (Measure.map_congr (ae_restrict_of_ae h)).trans (hi'.trans (Measure.map_congr ?_))
  apply Measure.ae_smul_measure
  exact h.symm

theorem independent_path {F : Ω → W} (hm : Measurable F) (hi : Stable A F) :
    IndepFun (path A) F freeSource := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  have h := congrArg (fun μ : Measure Motion => μ U) (path_restricted hm hi hv)
  simp only [Measure.map_apply (path_meas A) hu,Measure.restrict_apply (path_meas A hu),
    Measure.smul_apply,smul_eq_mul] at h
  exact h.trans (mul_comm _ _)

theorem independent_half (A : SmoothBasis) (ha : a ∈ Ioo (0:ℝ) 2) (k : ℕ) {E : Set B}
    (he : E = right ∨ E = rightᶜ) :
    IndepFun (path A) (fun x => ((projection A).lateral a (low ha)).part k x E) freeSource := by
  have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
    (fun h => h.symm ▸ right_meas.compl)
  exact independent_path ((((projection A).lateral a (low ha)).part k).measurable_coe hm)
    (fun J c => (combo (readings A J) c).unchanged_half ha k he)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
