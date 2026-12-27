import DiskDet.StripDiscrepancy

/-! The exact dilation law passes to the weak limit without moment assumptions. -/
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

theorem damped_limit {f : ℕ → ℝ≥0∞} {y : ℝ≥0∞} {v : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 y)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (exp (v n)) * f n) atTop (𝓝 y) := by
  have hc : Tendsto (fun n => ENNReal.ofReal (exp (v n))) atTop (𝓝 1) := by
    simpa only [exp_zero,ENNReal.ofReal_one] using
      (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hv))
  simpa only [one_mul] using ENNReal.Tendsto.mul hc (.inl one_ne_zero) hf (.inr ENNReal.one_ne_top)

theorem window_limit (ha : a ∈ Ioo (0:ℝ) 2) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝[>] 0)) (k : ℕ) {E : Set B} (he : E = right ∨ E = rightᶜ) :
    InProbability freeSource (fun n => windowMass A a (v n) (region k E))
      (fun ω => ((projection A).lateral a (low ha)).part k ω E) := by
  have hm : MeasurableSet E := he.elim (fun h => h.symm ▸ right_meas)
    (fun h => h.symm ▸ right_meas.compl)
  intro u hu
  obtain ⟨w,hw,hh⟩ := approx_limit A ha hv ht k he u hu
  refine ⟨w,hw,?_⟩
  have ht' := ((tendsto_nhdsWithin_iff.mp ht).1.comp (hu.comp hw).tendsto_atTop).const_mul (4:ℝ)
  rw [mul_zero] at ht'
  filter_upwards [hh,ae_all_iff.mpr (fun n => line_bounds A ha (hv n) k hm)] with ω hω h
  have hn := ht'.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (damped_limit hω hn) (damped_limit hω ht')
    (fun n => (h (u (w n))).1) (fun n => (h (u (w n))).2)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
