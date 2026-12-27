import DiskDet.StripEntranceTest

/-! Unit bounded continuous product tests determine a finite law of two continuous paths. -/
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

variable {G H : Motion → ℝ≥0∞}

namespace Joint
open scoped BoundedContinuousFunction

structure Nice (H : Motion → ℝ≥0∞) : Prop where
  meas : Measurable H
  cont : Continuous (fun f => (H f).toReal)
  le : ∀ f, H f ≤ 1

theorem nice_ext {μ ν : Measure Motion} [IsFiniteMeasure μ]
    (he : ∀ H, Nice H → (∫⁻ f, H f ∂μ) = ∫⁻ f, H f ∂ν) : μ = ν := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro F
  let c := ((nndist F 0 : ℝ≥0) : ℝ≥0∞)+1
  have hc : c ≠ 0 := by unfold c; positivity
  have hf : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.one_ne_top⟩
  let W := fun f => (F f : ℝ≥0∞) / c
  have hw : Nice W := by
    refine ⟨F.continuous.measurable.coe_nnreal_ennreal.div_const _,?_,?_⟩
    · simp only [W,ENNReal.toReal_div,ENNReal.coe_toReal]
      exact (continuous_subtype_val.comp F.continuous).div_const _
    intro f
    unfold W
    rw [ENNReal.div_le_iff hc hf,one_mul]
    exact (ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound F f)).trans
      (le_add_of_nonneg_right (zero_le _))
  have h := congrArg (fun r => c * r) (he W hw)
  dsimp only at h
  rw [← lintegral_const_mul _ hw.meas,← lintegral_const_mul _ hw.meas] at h
  simpa only [W,ENNReal.mul_div_cancel hc hf] using h

variable {μ ν : Measure (Motion × Motion)} [IsFiniteMeasure μ]

theorem one_side (hh : Nice H)
    (he : ∀ G, Nice G → (∫⁻ z, H z.1 * G z.2 ∂μ) = ∫⁻ z, H z.1 * G z.2 ∂ν)
    {E : Set Motion} (hE : MeasurableSet E) :
    (∫⁻ z in Prod.snd ⁻¹' E, H z.1 ∂μ) = ∫⁻ z in Prod.snd ⁻¹' E, H z.1 ∂ν := by
  let D := fun z : Motion × Motion => H z.1
  have hd : Measurable D := hh.meas.comp measurable_fst
  haveI : IsFiniteMeasure (μ.withDensity D) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact lt_of_le_of_lt (lintegral_mono (fun z => hh.le z.1))
      (by rw [lintegral_const,one_mul]; exact measure_lt_top _ _)
  have h : (μ.withDensity D).map Prod.snd = (ν.withDensity D).map Prod.snd := by
    apply nice_ext
    intro G hg
    have hv : Measurable (fun z : Motion × Motion => G z.2) := hg.meas.comp measurable_snd
    rw [lintegral_map hg.meas measurable_snd,lintegral_map hg.meas measurable_snd,
      lintegral_withDensity_eq_lintegral_mul _ hd hv,lintegral_withDensity_eq_lintegral_mul _ hd hv]
    exact he G hg
  have hv := congrArg (fun ρ : Measure Motion => ρ E) h
  dsimp only at hv
  rwa [Measure.map_apply measurable_snd hE,Measure.map_apply measurable_snd hE,
    withDensity_apply _ (hE.preimage measurable_snd),withDensity_apply _ (hE.preimage measurable_snd)] at hv

theorem joint_ext (he : ∀ H G, Nice H → Nice G →
    (∫⁻ z, H z.1 * G z.2 ∂μ) = ∫⁻ z, H z.1 * G z.2 ∂ν) : μ = ν := by
  apply Measure.ext_prod
  intro U V hu hv
  have h : (μ.restrict (Prod.snd ⁻¹' V)).map Prod.fst =
      (ν.restrict (Prod.snd ⁻¹' V)).map Prod.fst := by
    apply nice_ext
    intro H hh
    rw [lintegral_map hh.meas measurable_fst,lintegral_map hh.meas measurable_fst]
    exact one_side hh (fun G hg => he H G hh hg) hv
  have hx := congrArg (fun ρ : Measure Motion => ρ U) h
  dsimp only at hx
  rw [Measure.map_apply measurable_fst hu,Measure.map_apply measurable_fst hu,
    Measure.restrict_apply (hu.preimage measurable_fst),Measure.restrict_apply (hu.preimage measurable_fst)] at hx
  exact hx

end Joint

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
