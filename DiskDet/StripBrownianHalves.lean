import DiskDet.StripFullIndependent

/-! The two continuous halves of the radial Brownian motion are independent. -/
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


def forward (A : SmoothBasis) (ω : Ω) : Motion where
  toFun t := path A ω |t|
  continuous_toFun := (path A ω).continuous.comp continuous_abs

def backward (A : SmoothBasis) (ω : Ω) : Motion where
  toFun t := path A ω (-|t|)
  continuous_toFun := (path A ω).continuous.comp continuous_abs.neg

theorem forward_meas (A : SmoothBasis) : Measurable (forward A) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => eval_meas A |(i:ℝ)|)

theorem backward_meas (A : SmoothBasis) : Measurable (backward A) :=
  eval_embed.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => eval_meas A (-|(i:ℝ)|))

def positive (A : SmoothBasis) (J : Finset ℚ) (i : J) := atTime A |(i.val:ℝ)|

theorem fixed_backward (A : SmoothBasis) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    ∀ᵐ ω ∂(atTime A s).law u, backward A ((atTime A s).move u ω) = backward A ω := by
  filter_upwards [move_path A s u] with ω h
  apply ContinuousMap.ext
  intro t
  have h₀ : Grid.ramp 0 s (-|t|) = 0 := by
    simp only [Grid.ramp,ContinuousMap.coe_mk,abs_zero,abs_of_nonneg hs,sub_zero,
      abs_of_nonpos (show -|t| - s ≤ 0 by linarith [abs_nonneg t]),abs_neg,abs_abs]
    ring
  change path A _ (-|t|) = path A ω (-|t|)
  rw [h,ContinuousMap.sub_apply,ContinuousMap.smul_apply,h₀,smul_zero,sub_zero]

theorem backward_stable (A : SmoothBasis) (J : Finset ℚ) (c : J → ℝ) (u : ℝ) :
    ((combo (positive A J) c).law u).map (backward A) = freeSource.map (backward A) := by
  have h (i : J) := fixed_backward A (abs_nonneg (i.val:ℝ))
  apply (combo (positive A J) c).of_move (backward_meas A) u
  exact combo_fixed (F := backward A) (positive A J) c h u

theorem forward_restricted (A : SmoothBasis) {V : Set Motion} (hv : MeasurableSet V) :
    let E := backward A ⁻¹' V
    (freeSource.restrict E).map (forward A) = (freeSource E • freeSource).map (forward A) := by
  intro E
  letI : IsFiniteMeasure (freeSource E • freeSource) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact measure_lt_top _ _⟩
  apply Function.LeftInverse.injective (show Function.LeftInverse (Measure.comap rationalEval)
    (Measure.map rationalEval) from fun μ => eval_embed.comap_map μ)
  have hr := eval_embed.measurable.comp (forward_meas A)
  rw [Measure.map_map eval_embed.measurable (forward_meas A),
      Measure.map_map eval_embed.measurable (forward_meas A)]
  let M : ∀ J : Finset ℚ, Measure (J → ℝ) :=
    fun J => ((freeSource E • freeSource).map (rationalEval ∘ forward A)).map
      (J.restrict («π» := fun _ => ℝ))
  letI (J : Finset ℚ) : IsFiniteMeasure (M J) := by unfold M; infer_instance
  apply IsProjectiveLimit.unique (P := M) _ (fun _ => rfl)
  intro J
  have hj : Measurable (J.restrict («π» := fun _ => ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  unfold M
  rw [Measure.map_map hj hr,Measure.map_map hj hr]
  have h : J.restrict («π» := fun _ => ℝ) ∘ (rationalEval ∘ forward A)
      =ᵐ[freeSource] observe (positive A J) := by
    filter_upwards [ae_all_iff.mpr (fun i : J => modification A |(i.val:ℝ)|)] with ω hω
    funext i
    exact hω i
  have hm := backward_meas A
  have hi' := restricted_vector (positive A J) (hm hv) (fun c =>
    (combo (positive A J) c).event hm (backward_stable A J c) hv)
  refine (Measure.map_congr (ae_restrict_of_ae h)).trans (hi'.trans (Measure.map_congr ?_))
  apply Measure.ae_smul_measure
  exact h.symm


theorem independent_halves (A : SmoothBasis) :
    IndepFun (forward A) (backward A) freeSource := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  have h := congrArg (fun μ : Measure Motion => μ U) (forward_restricted A hv)
  simp only [Measure.map_apply (forward_meas A) hu,Measure.restrict_apply (forward_meas A hu),
    Measure.smul_apply,smul_eq_mul] at h
  exact h.trans (mul_comm _ _)

end Direction

end Fixed
end Radius
end DiskDet.TripleAction.Strip
