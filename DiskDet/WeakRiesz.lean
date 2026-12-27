import DiskDet.RadialMeanCauchy
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A countable weak convergence criterion for the compact boundary -/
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

local instance : SecondCountableTopology Boundary :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

abbrev BTest := Boundary →ᵇ ℝ≥0

def denseTest (j : ℕ) : BTest := BoundedContinuousFunction.mkOfCompact
  (TopologicalSpace.denseSeq C(Boundary, ℝ≥0) j)

theorem dense_tests : DenseRange denseTest := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq C(Boundary, ℝ≥0)).exists_dist_lt
    f.toContinuousMap hε
  refine ⟨i,?_⟩
  change dist f.toContinuousMap (TopologicalSpace.denseSeq _ i) < ε
  exact hi

theorem weak_riesz (ν : ℕ → FiniteMeasure Boundary)
    (hc : ∀ f : BTest, CauchySeq (fun n => (ν n).testAgainstNN f)) :
    ∃ μ : FiniteMeasure Boundary, Tendsto ν atTop (𝓝 μ) := by
  choose L hL using fun f => cauchySeq_tendsto_of_complete (hc f)
  let wrap := fun f : CompactlySupportedContinuousMap Boundary ℝ≥0 =>
    BoundedContinuousFunction.mkOfCompact f.toContinuousMap
  let A : CompactlySupportedContinuousMap Boundary ℝ≥0 →ₗ[ℝ≥0] ℝ≥0 :=
    { toFun := fun f => L (wrap f)
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (wrap (f+g)))
        have he : wrap (f+g) = wrap f + wrap g := by ext; rfl
        simp_rw [he,FiniteMeasure.testAgainstNN_add]
        exact (hL (wrap f)).add (hL (wrap g))
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (hL (wrap (c • f)))
        have he : wrap (c • f) = c • wrap f := by ext; rfl
        simp_rw [he,FiniteMeasure.testAgainstNN_smul]
        exact (hL (wrap f)).const_smul c }
  have hfin : IsFiniteMeasure (NNRealRMK.rieszMeasure A) := by
    let u : CompactlySupportedContinuousMap Boundary ℝ≥0 :=
      ⟨1,HasCompactSupport.of_compactSpace _⟩
    have h := NNRealRMK.lintegral_rieszMeasure A u
    change (∫⁻ _x, ((1 : ℝ≥0) : ℝ≥0∞) ∂NNRealRMK.rieszMeasure A) = _ at h
    rw [ENNReal.coe_one,lintegral_const,one_mul] at h
    exact ⟨h.trans_lt ENNReal.coe_lt_top⟩
  let μ : FiniteMeasure Boundary := ⟨NNRealRMK.rieszMeasure A,hfin⟩
  refine ⟨μ,FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr fun f => ?_⟩
  have he : μ.testAgainstNN f = L f := by
    let g : CompactlySupportedContinuousMap Boundary ℝ≥0 :=
      ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
    rw [← ENNReal.coe_inj,FiniteMeasure.testAgainstNN_coe_eq]
    exact NNRealRMK.lintegral_rieszMeasure A g
  rw [he]
  exact hL f

theorem dense_cauchy (ν : ℕ → FiniteMeasure Boundary)
    (hc : CauchySeq (fun n => (ν n).mass))
    (hd : ∀ j, CauchySeq (fun n => (ν n).testAgainstNN (denseTest j))) (f : BTest) :
    CauchySeq (fun n => (ν n).testAgainstNN f) := by
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  have hm := (NNReal.tendsto_coe.mpr hA).eventually
    (gt_mem_nhds (show (A : ℝ) < A+1 by linarith))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨j,hj⟩ := dense_tests.exists_dist_lt f (show 0 < ε/3 / ((A:ℝ)+1) by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hd j) (ε/3) (by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hm
  have h (n : ℕ) (hn : M ≤ n) :
      dist ((ν n).testAgainstNN f) ((ν n).testAgainstNN (denseTest j)) < ε/3 := by
    apply ((ν n).testAgainstNN_lipschitz.dist_le_mul f (denseTest j)).trans_lt
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt (hM n hn)) dist_nonneg)
      ((lt_div_iff₀ (by positivity)).mp hj)
  refine ⟨max N M,fun m hm n hn => ?_⟩
  apply (dist_triangle4 _ ((ν m).testAgainstNN (denseTest j)) ((ν n).testAgainstNN (denseTest j)) _).trans_lt
  have h1 := h m (le_trans (le_max_right _ _) hm)
  have h2 := h n (le_trans (le_max_right _ _) hn)
  have h3 := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  rw [dist_comm] at h2
  linarith

end Barrier

end Chart
end DiskDet.Sobolev

