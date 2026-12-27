import DiskDet.StripFixed
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Restriction to a continuity set commutes with weak limits of finite
measures, even for tests whose limiting integral vanishes. -/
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
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure B
local instance : Nonempty B := ⟨rim.symm unitMark⟩

variable {μ : FM} {ν : ℕ → FM} {E : Set B}

theorem set_limit (h : Tendsto ν atTop (𝓝 μ)) (he : (μ : Measure B) (frontier E) = 0) :
    Tendsto (fun n => ν n E) atTop (𝓝 (μ E)) := by
  by_cases hz : μ = 0
  · subst μ
    have hmass := h.mass
    rw [FiniteMeasure.zero_mass] at hmass
    change Tendsto (fun n => ν n E) atTop (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmass
      (fun _ => zero_le _) (fun n => (ν n).apply_le_mass E)
  have hn : μ.normalize (frontier E) = 0 := by
    have hy : μ (frontier E) = 0 := by
      change ((μ : Measure B) (frontier E)).toNNReal = 0
      rw [he,ENNReal.toNNReal_zero]
    rw [μ.self_eq_mass_mul_normalize] at hy
    exact (mul_eq_zero.mp hy).resolve_left (μ.mass_nonzero_iff.mpr hz)
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto h hz) hn
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h.mass.mul ht

def weighted (μ : FM) (f : B →ᵇ ℝ≥0) : FM :=
  ⟨(μ : Measure B).withDensity (fun u => f u),by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact f.lintegral_lt_top_of_nnreal _⟩

theorem weight_test (μ : FM) (f g : B →ᵇ ℝ≥0) :
    (weighted μ f).testAgainstNN g = μ.testAgainstNN (f*g) := by
  rw [← ENNReal.coe_inj,FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  exact (lintegral_withDensity_eq_lintegral_mul _
    f.continuous.measurable.coe_nnreal_ennreal g.continuous.measurable.coe_nnreal_ennreal).trans
      (lintegral_congr fun u => (ENNReal.coe_mul _ _).symm)

theorem weighted_limit (h : Tendsto ν atTop (𝓝 μ)) {F : ℕ → B →ᵇ ℝ≥0} {f : B →ᵇ ℝ≥0}
    (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => weighted (ν n) (F n)) atTop (𝓝 (weighted μ f)) := by
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro g
  simp only [weight_test]
  have ht : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 f.toContinuousMap) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf)
  have hg := ht.mul (tendsto_const_nhds (x := g.toContinuousMap))
  apply varying_test h
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hg)

theorem restricted_test (μ : FM) (he : MeasurableSet E) (f : B →ᵇ ℝ≥0) :
    (μ.restrict E).testAgainstNN f = weighted μ f E := by
  rw [← ENNReal.coe_inj,FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.restrict_measure_eq]
  change _ = ((((μ : Measure B).withDensity (fun u => f u)) E).toNNReal : ℝ≥0∞)
  rw [withDensity_apply _ he, ENNReal.coe_toNNReal]
  exact ne_top_of_le_ne_top (f.lintegral_lt_top_of_nnreal (μ : Measure B)).ne
    (setLIntegral_le_lintegral _ _)

theorem restrict_limit (h : Tendsto ν atTop (𝓝 μ)) (he : MeasurableSet E)
    (hn : (μ : Measure B) (frontier E) = 0) :
    Tendsto (fun n => (ν n).restrict E) atTop (𝓝 (μ.restrict E)) := by
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp only [restricted_test _ he]
  exact set_limit (weighted_limit h tendsto_const_nhds) (withDensity_absolutelyContinuous _ _ hn)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
