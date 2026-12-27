import DiskDet.ChaosGap
import DiskDet.FrostmanCompact

/-! # Small-mass probabilities in the weak limit -/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace LowerTail

open Frostman

open DiskDet.GaussianDistance

def event (C : (ℕ → ℝ) → FiniteMeasure Boundary) (k : ℕ) :=
  {x | (C x : Measure Boundary) univ < threshold k}

theorem event_meas {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary))) (k : ℕ) :
    MeasurableSet (event C k) :=
  measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const

theorem limit_tail {a r : ℝ} (ha : 0 < a) (ha' : a < 2) (hr : 0 < r)
    {s : ℕ → ℕ} {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hs : Tendsto s atTop atTop) (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∃ H : ℝ≥0∞, H ≠ ⊤ ∧ ∀ k, Pstd (event C k) ≤ H * ex (-r * k) := by
  obtain ⟨l,H,hH,h⟩ := radial_tail ha ha' hr
  refine ⟨H,hH,fun k => ?_⟩
  let f (i : ℕ) := (small a (s i) k).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
  have hi (i) : Measurable (f i) := measurable_const.indicator (small_meas _ _ _)
  have hb : (fun i => ∫⁻ x, f i x ∂Pstd) ≤ᶠ[atTop] (fun _ => H * ex (-r*k)) := by
    filter_upwards [hs.eventually (eventually_ge_atTop l)] with i hsi
    simp only [f,lintegral_indicator (small_meas _ _ _),Pi.one_apply,setLIntegral_const,one_mul]
    exact h _ hsi k
  have ht := (lintegral_liminf_le (μ := Pstd) hi).trans (liminf_le_liminf hb)
  rw [liminf_const] at ht
  apply le_trans _ ht
  rw [← one_mul (Pstd _),← setLIntegral_const,← lintegral_indicator (event_meas hm k)]
  apply lintegral_mono_ae
  filter_upwards [hl,regular_ae] with x hx hx'
  by_cases he : x ∈ event C k
  · rw [indicator_of_mem he]
    have hlim := (mass_limit hx).eventually (gt_mem_nhds
      (show (C x : Measure Boundary) univ < threshold k from he))
    have hEq : (fun i => f i x) =ᶠ[atTop] (fun _ => (1 : ℝ≥0∞)) := by
      filter_upwards [hlim] with i hi
      exact indicator_of_mem (show x ∈ small a (s i) k from ⟨hx',hi⟩) _
    rw [liminf_congr hEq,liminf_const]
  rw [indicator_of_notMem he]
  exact zero_le _

theorem threshold_real (k : ℕ) :
    threshold k = ENNReal.ofReal (1/2 * Real.exp (-(k:ℝ))) :=
  (ENNReal.ofReal_mul (by norm_num)).symm

theorem threshold_zero : Tendsto threshold atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (-b)] with n hn
    linarith
  have h := ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp hn).const_mul (1/2))
  rw [mul_zero,ENNReal.ofReal_zero] at h
  exact h.congr' (Eventually.of_forall fun i => (threshold_real i).symm)

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


