import DiskDet.StripMovingExistence

/-! The centered harmonic readings after a single boundary insertion belong to the Gaussian support. -/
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

def admissibleReads : Set V := Palm.recenter ⁻¹' Palm.field_support.choose

theorem admissible_meas : MeasurableSet admissibleReads :=
  Palm.field_support.choose_spec.1.preimage (show Measurable Palm.recenter from
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0))

theorem admissible_add {v : V} (h : v ∈ admissibleReads) (d : ℝ) :
    (fun i => v i + d) ∈ admissibleReads := by
  change Palm.recenter _ ∈ Palm.field_support.choose
  rw [show Palm.recenter (fun i => v i + d) = Palm.recenter v by
    funext i; simp only [Palm.recenter,add_sub_add_right_eq_sub]]
  exact h

theorem third_support : ∀ᵐ u ∂mCircle, ∀ᵐ x ∂Pstd,
    (Palm.push a u (Palm.record ha.1 ha.2 x)).1 ∈ admissibleReads := by
  let H := admissibleReadsᶜ.indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable H := measurable_const.indicator admissible_meas.compl
  have h := Palm.one ha.1 ha.2 (F := fun p => H p.2.1) (hm.comp measurable_snd.fst)
  have hz : ∀ᵐ x ∂Pstd, H (Palm.record ha.1 ha.2 x).1 = 0 := by
    filter_upwards [Palm.field_support.choose_spec.2.1,Palm.regularSample_ae] with x hx hr
    apply indicator_of_notMem
    apply notMem_compl_iff.mpr
    change Palm.recenter (Palm.observe x) ∈ Palm.field_support.choose
    have he := Palm.recenter_read hr 0
    simp only [add_zero] at he
    rw [he]
    exact hx
  have he : (∫⁻ u, ∫⁻ x, H (Palm.push a u (Palm.record ha.1 ha.2 x)).1 ∂Pstd ∂mCircle) = 0 := by
    refine h.symm.trans ((lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero)
    filter_upwards [hz] with x hx
    simp only [hx,lintegral_zero]
  have hx : Measurable (fun p : U × V => H (Palm.push a p.1 (Palm.record ha.1 ha.2 p.2)).1) :=
    hm.comp (measurable_snd.comp ((addRoot_meas a).comp
      (measurable_fst.prodMk (Palm.observe_meas.comp measurable_snd))))
  filter_upwards [(lintegral_eq_zero_iff hx.lintegral_prod_right').mp he] with u hu
  have hm' : Measurable (fun x => H (Palm.push a u (Palm.record ha.1 ha.2 x)).1) :=
    hm.comp ((Palm.push_meas _ _).comp (Palm.record_meas ha.1 ha.2)).fst
  filter_upwards [(lintegral_eq_zero_iff hm').mp hu] with x hx
  by_contra hn
  change H (Palm.push a u (Palm.record ha.1 ha.2 x)).1 = 0 at hx
  unfold H at hx
  rw [indicator_of_mem (show (Palm.push a u (Palm.record ha.1 ha.2 x)).1 ∈ admissibleReadsᶜ from hn)] at hx
  exact one_ne_zero hx

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
