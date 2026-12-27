import DiskDet.StripLimit
import DiskDet.StripProbability

/-! The moment of order three quarters suffices to define the
power-biased law on an entire left neighborhood of two. -/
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

def power (p : ℝ) (x : Pair) := ((finite x.2).mass : ℝ) ^ p

theorem mass_meas : Measurable (fun x : Pair => ((finite x.2).mass : ℝ)) :=
  (FiniteMeasure.continuous_mass.comp (show Continuous (fun x : Pair => finite x.2)
    from continuous_snd)).measurable.coe_nnreal_real

theorem power_meas (p : ℝ) : Measurable (power p) := mass_meas.pow_const _

theorem valid_of_moment {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (hr : exponent a ≤ 3/4)
    {μ : ProbabilityMeasure Pair} (hp : ∀ᵐ x ∂μ.toMeasure, finite x.2 ≠ 0)
    (hi : Integrable (power (3/4)) μ.toMeasure) : Valid a (records μ) := by
  refine ⟨records_positive hp,?_⟩
  rw [records,ProbabilityMeasure.toMeasure_map,
    integrable_map_measure (weight_meas a).aestronglyMeasurable record_meas.aemeasurable]
  change Integrable (power (exponent a)) μ.toMeasure
  refine ((integrable_const (1:ℝ)).add hi).mono' (power_meas _).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  let z : ℝ := (finite x.2).mass
  have hz : 0 ≤ z := NNReal.coe_nonneg _
  change ‖z ^ exponent a‖ ≤ 1 + z ^ (3/4:ℝ)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
  rcases le_total z 1 with h|h
  · exact (Real.rpow_le_one hz h (exponent_nonneg ha)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hz _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hr).trans (le_add_of_nonneg_left zero_le_one)

theorem bound_on_exponent {a : ℝ} (ha : 16/7 ≤ a^2) : exponent a ≤ 3/4 := by
  rw [exponent,sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < a^2)]
  linarith

end Radius
end DiskDet.TripleAction.Strip
