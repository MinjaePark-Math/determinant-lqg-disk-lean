import DiskDet.StripMomentDriver

/-! The two candidate laws are supported on even nonpositive continuous paths starting at zero. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

namespace Shape
open scoped BoundedContinuousFunction

def space : Set Motion := {f | (∀ s : ℝ, f s ≤ 0) ∧ (∀ s : ℝ, f (-s) = f s) ∧ f 0 = 0}

theorem closed : IsClosed space := by
  simp only [space,setOf_and,setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_le (continuous_eval_const _) continuous_const).inter
    ((isClosed_iInter fun _ => isClosed_eq (continuous_eval_const _) (continuous_eval_const _)).inter
      (isClosed_eq (continuous_eval_const _) continuous_const))

instance space_polish : PolishSpace space := closed.polishSpace

theorem plus_mem (g : Motion) (h : ∀ s, g s ≤ 0) (hz : g 0 = 0) : plus g ∈ space := by
  refine ⟨fun s => h |s|,?_,?_⟩
  · intro s
    simp [plus]
  simp [plus,hz]

theorem centered_mem (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, f ∈ space := by
  rw [rightLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff plus_meas.aemeasurable closed.measurableSet).mpr
  change ∀ᵐ g ∂(peakMass A ha)⁻¹ • centeredMeasure A ha, plus g ∈ space
  apply Measure.ae_smul_measure
  apply (ae_map_iff (centered_meas A ha).aemeasurable (plus_meas closed.measurableSet)).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [centered_strict A ha] with ω hω
  refine plus_mem _ (fun s => ?_) (centered_zero A ha ω)
  by_cases h : s = 0
  · rw [h,centered_zero]
  exact (hω s h).le

open Reconstruct

theorem norm_mem (a : ℝ) : ∀ᵐ f ∂(normHalf A a).toMeasure, f ∈ space := by
  rw [normHalf,ProbabilityMeasure.coe_mk,normLaw,driver,
    Measure.map_map (norm_meas _) (lift_meas A),
    Measure.map_map plus_meas ((norm_meas _).comp (lift_meas A))]
  apply (ae_map_iff (plus_meas.comp ((norm_meas _).comp (lift_meas A))).aemeasurable
    closed.measurableSet).mpr
  unfold tripleLaw
  have h := path_zero A
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h),
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)] with ω h₁ h₂ h₃
  apply plus_mem
  · exact fun _ => neg_nonpos.mpr (sqrt_nonneg _)
  change -√((path A ω.1 0 + drift a * |(0:ℝ)|)^2 +
    (path A ω.2.1 0)^2 + (path A ω.2.2 0)^2) = 0
  simp [h₁,h₂,h₃]

end Shape

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
