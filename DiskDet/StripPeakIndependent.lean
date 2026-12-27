import DiskDet.StripGridFactor

/-! The complete positive and negative time paths seen from the maximum are independent. -/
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
open scoped BoundedContinuousFunction
local notation "BC" => Motion →ᵇ ℝ≥0

variable {μ : Measure Motion}

theorem extend_tests {g : Motion → Motion} (hg : Measurable g)
    {ν : Measure Motion} [IsFiniteMeasure ν] {r : ℝ≥0∞}
    (h : ∀ F : BC, (∫⁻ ω, (F (g ω) : ℝ≥0∞) ∂ν) =
      r * ∫⁻ ω, (F (g ω) : ℝ≥0∞) ∂μ)
    {E : Set Motion} (he : MeasurableSet E) :
    ν (g ⁻¹' E) = r * μ (g ⁻¹' E) := by
  have hh : ν.map g = r • μ.map g := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro F
    have hf := F.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf hg,lintegral_map hf hg,h]
  rw [← Measure.map_apply hg he,hh,Measure.smul_apply,smul_eq_mul,Measure.map_apply hg he]

theorem one_event (ha : a ∈ Ioo (0:ℝ) 2) (F : BC) {V : Set Motion} (hv : MeasurableSet V) :
    let μ := (centeredLaw A ha).toMeasure
    (∫⁻ ω in minus ⁻¹' V, (F (plus ω) : ℝ≥0∞) ∂μ) =
      μ (minus ⁻¹' V) * ∫⁻ ω, (F (plus ω) : ℝ≥0∞) ∂μ := by
  intro μ
  let f := fun ω => (F (plus ω) : ℝ≥0∞)
  have hf : Measurable f := (F.continuous.measurable.comp plus_meas).coe_nnreal_ennreal
  letI : IsFiniteMeasure (μ.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (nndist F 0 : ℝ≥0∞))
      fun ω => ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound F _)) ?_
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.coe_lt_top
  rw [mul_comm,← withDensity_apply f (minus_meas hv)]
  apply extend_tests minus_meas _ hv
  intro G
  rw [lintegral_withDensity_eq_lintegral_mul _ hf
    (show Measurable (fun ω => (G (minus ω) : ℝ≥0∞)) from
      (G.continuous.measurable.comp minus_meas).coe_nnreal_ennreal)]
  exact peak_tests A ha F G

theorem centered_independent (ha : a ∈ Ioo (0:ℝ) 2) :
    IndepFun plus minus (centeredLaw A ha).toMeasure := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro U V hu hv
  rw [← Measure.restrict_apply (plus_meas hu),mul_comm]
  exact extend_tests plus_meas (fun F => one_event A ha F hv) hu

theorem half_criterion (ha : a ∈ Ioo (0:ℝ) 2) :
    (centeredLaw A ha).toMeasure = Reconstruct.normLaw A a ↔
      (centeredLaw A ha).toMeasure.map plus = (Reconstruct.normLaw A a).map plus := by
  rw [radial_criterion, and_iff_right (centered_independent A ha)]

end Contest
end DiskDet.DiameterGreen.Grid
