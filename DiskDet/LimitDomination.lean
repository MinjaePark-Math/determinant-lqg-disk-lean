import DiskDet.RetainedLaw
import DiskDet.FrostmanCompact

/-! # Two-shift domination survives weak limits -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation

open Metric
open scoped BoundedContinuousFunction

theorem limit_dom {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    {F G : X → X} (hF : Continuous F) (hG : Continuous G)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (h : Tendsto p atTop (𝓝 q))
    (hd : ∀ᶠ n in atTop, c • (p n).toMeasure ≤ (p n).toMeasure.map F + (p n).toMeasure.map G) :
    q.toMeasure ≪ q.toMeasure.map F + q.toMeasure.map G := by
  let ν : Measure X := q.toMeasure.map F + q.toMeasure.map G
  have H (f : X →ᵇ ℝ≥0) : c * (∫⁻ x, f x ∂q.toMeasure) ≤ ∫⁻ x, f x ∂ν := by
    unfold ν
    rw [lintegral_add_measure]
    have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p q h hF) f
    have h2 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p q h hG) f
    simp only [ProbabilityMeasure.toMeasure_map] at h1 h2
    apply le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (a := c)
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h f) (Or.inr hc')) (h1.add h2)
    filter_upwards [hd] with n hn
    have hh : (∫⁻ x, f x ∂(c • (p n).toMeasure)) ≤
        ∫⁻ x, f x ∂((p n).toMeasure.map F + (p n).toMeasure.map G) := lintegral_mono' hn le_rfl
    simpa only [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul] using hh
  have hK (K : Set X) (hcl : IsClosed K) : c * q.toMeasure K ≤ ν K := by
    have hd' (n : ℕ) : 0 < (1:ℝ) / (n+1) := by positivity
    apply le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul (a := c)
      (tendsto_lintegral_thickenedIndicator_of_isClosed q.toMeasure hcl hd'
        tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr hc'))
      (tendsto_lintegral_thickenedIndicator_of_isClosed ν hcl hd' tendsto_one_div_add_atTop_nhds_zero_nat)
    exact fun n => H (thickenedIndicator (hd' n) K)
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top q.toMeasure _)]
  apply le_antisymm _ (zero_le _)
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hcl => ?_
  exact ((mul_eq_zero.mp (le_zero_iff.mp ((hK K hcl).trans (measure_mono_null hKA h0).le))).resolve_left hc).le

end Retained

end DiskDet.Sobolev.Change

