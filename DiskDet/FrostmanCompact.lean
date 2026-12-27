import DiskDet.CircleAtomless
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak compactness and order for submeasures of a convergent sequence -/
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

namespace Frostman

theorem extract {μ ν : ℕ → FiniteMeasure Boundary} {M : FiniteMeasure Boundary}
    (hm : Tendsto μ atTop (𝓝 M)) (hle : ∀ n, (ν n : Measure Boundary) ≤ μ n) :
    ∃ (s : ℕ → ℕ) (N : FiniteMeasure Boundary), StrictMono s ∧
      Tendsto (ν ∘ s) atTop (𝓝 N) := by
  let T (n j : ℕ) := (ν n).testAgainstNN (sampleTest j)
  have hb (j : ℕ) : BddAbove (range fun n => T n j) := by
    obtain ⟨c,hc⟩ := (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hm
      (sampleTest j)).bddAbove_range
    refine ⟨c,forall_mem_range.mpr fun n => le_trans ?_ (hc (mem_range_self n))⟩
    rw [← ENNReal.coe_le_coe,FiniteMeasure.testAgainstNN_coe_eq,
      FiniteMeasure.testAgainstNN_coe_eq]
    exact lintegral_mono' (hle n) le_rfl
  choose c hc using hb
  have hcomp : IsCompact (Icc (0 : ℕ → ℝ≥0) c) := isCompact_Icc
  obtain ⟨v,_,s,hs,ht⟩ := hcomp.tendsto_subseq (x := T)
    (fun n => ⟨fun j => zero_le _,fun j => hc j (mem_range_self n)⟩)
  have hd (j : ℕ) := (tendsto_pi_nhds.mp ht j).cauchySeq
  have hz : CauchySeq fun i => ((ν ∘ s) i).mass := by
    simpa only [T,Function.comp_apply,sampleTest,FiniteMeasure.testAgainstNN_one] using hd 0
  obtain ⟨N,hN⟩ := weak_riesz (ν ∘ s) (dense_cauchy _ hz fun j => hd (j+1))
  exact ⟨s,N,hs,hN⟩

theorem mass_limit {μ : ℕ → FiniteMeasure Boundary} {M : FiniteMeasure Boundary}
    (hm : Tendsto μ atTop (𝓝 M)) :
    Tendsto (fun i => (μ i : Measure Boundary) univ) atTop (𝓝 ((M : Measure Boundary) univ)) := by
  have h := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hm 1
  simpa using h

theorem shrink : Tendsto delta atTop (𝓝 0) := by
  have hn : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  exact Real.tendsto_exp_atBot.comp hn

theorem dominated {μ ν : ℕ → FiniteMeasure Boundary} {M N : FiniteMeasure Boundary}
    (hm : Tendsto μ atTop (𝓝 M)) (hn : Tendsto ν atTop (𝓝 N))
    (hle : ∀ n, (ν n : Measure Boundary) ≤ μ n) :
    (N : Measure Boundary) ≤ M := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (N : Measure Boundary) _)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => le_trans ?_
    (measure_mono (μ := (M : Measure Boundary)) hK)
  apply le_of_tendsto_of_tendsto'
    (tendsto_lintegral_thickenedIndicator_of_isClosed (N : Measure Boundary) hc delta_pos shrink)
    (tendsto_lintegral_thickenedIndicator_of_isClosed (M : Measure Boundary) hc delta_pos shrink)
  intro k
  let f := thickenedIndicator (delta_pos k) K
  exact le_of_tendsto_of_tendsto'
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hn f)
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hm f)
    (fun i => lintegral_mono' (hle i) le_rfl)

theorem open_lower {μ : ℕ → FiniteMeasure Boundary} {M : FiniteMeasure Boundary}
    (hm : Tendsto μ atTop (𝓝 M)) {U : Set Boundary} (hu : IsOpen U) :
    (M : Measure Boundary) U ≤ liminf (fun i => (μ i : Measure Boundary) U) atTop := by
  have hc := FiniteMeasure.limsup_measure_closed_le_of_tendsto hm hu.isClosed_compl
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have hs : t + (M : Measure Boundary) Uᶜ < (M : Measure Boundary) univ := by
    rw [← measure_add_measure_compl hu.measurableSet]
    exact ENNReal.add_lt_add_right (measure_ne_top (M : Measure Boundary) Uᶜ) ht'
  obtain ⟨v,hv,hv'⟩ := exists_between hs
  have hcv : (M : Measure Boundary) Uᶜ < v - t := by
    by_contra! he
    exact hv.not_ge (by rw [add_comm]; exact tsub_le_iff_right.mp he)
  have h₁ := eventually_lt_of_limsup_lt (hc.trans_lt hcv)
  have h₂ := (mass_limit hm).eventually (lt_mem_nhds hv')
  obtain ⟨i,hi,hi',hi''⟩ := ((frequently_lt_of_liminf_lt (h := ht)).and_eventually (h₁.and h₂)).exists
  have hle : (μ i : Measure Boundary) univ ≤ v := by
    rw [← measure_add_measure_compl hu.measurableSet]
    exact (add_le_add hi.le hi'.le).trans (add_tsub_cancel_of_le ((le_self_add : t ≤ t + (M : Measure Boundary) Uᶜ).trans hv.le)).le
  exact hi''.not_ge hle

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

