import DiskDet.RadialMeasureLimit
import DiskDet.CriticalLength

/-! # Aligning any subsequence with a fixed weak limit by a countable set of tests -/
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

theorem common_zero (F : ℕ → ℕ → (ℕ → ℝ) → ℝ≥0∞)
    (hm : ∀ j n, Measurable (F j n))
    (hz : ∀ j, Tendsto (fun i => ∫⁻ x, F j i x ∂Pstd) atTop (𝓝 0)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ x ∂Pstd, ∀ j, Tendsto (fun i => F j (v i) x) atTop (𝓝 0) := by
  have h (k : ℕ) : ∀ᶠ i in atTop, ∀ j ∈ (↑(Finset.range (k+1)) : Set ℕ),
      (∫⁻ x, F j i x ∂Pstd) ≤ ENNReal.ofReal (delta k) := by
    rw [eventually_all_finite (Finset.range (k+1)).finite_toSet]
    intro j _
    exact (hz j).eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (delta_pos k)))
  choose N hN using fun k => eventually_atTop.1 (h k)
  let v (k : ℕ) := k + (Finset.range (k+1)).sup N
  have hv : StrictMono v := by
    intro i j hij
    have hsub : Finset.range (i+1) ⊆ Finset.range (j+1) := Finset.range_mono (by omega)
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono hsub)
  have he (i) : N i ≤ v i :=
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega : i < i+1))).trans (Nat.le_add_left _ _)
  refine ⟨v,hv,ae_all_iff.mpr fun j => ?_⟩
  have hd (k) : (∫⁻ x, F j (v (k+j)) x ∂Pstd) ≤ ENNReal.ofReal (delta k) :=
    (hN (k+j) _ (he _) j (Finset.mem_range.mpr (by omega))).trans
      (ENNReal.ofReal_le_ofReal (delta_anti (by omega)))
  have hfin : (∫⁻ x, ∑' k, F j (v (k+j)) x ∂Pstd) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm j _).aemeasurable)]
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hd).trans_lt
    simp only [delta]
    simpa using (lt_top_iff_ne_top.mpr (series (t := 1) one_pos 0))
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum (fun k => hm j (v (k+j)))) hfin] with x hx
  apply (tendsto_add_atTop_iff_nat j).mp
  have ht := ENNReal.tendsto_sum_nat_add _ hx.ne
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
  intro i
  simpa only [zero_add] using (ENNReal.le_tsum (f := fun k => F j (v (k+i+j)) x) 0)

theorem dense_limit {ν : ℕ → FiniteMeasure Boundary} {μ : FiniteMeasure Boundary}
    (ht : ∀ j, Tendsto (fun n => (ν n).testAgainstNN (sampleTest j)) atTop
      (𝓝 (μ.testAgainstNN (sampleTest j)))) : Tendsto ν atTop (𝓝 μ) := by
  have h := ht 0
  simp only [sampleTest,FiniteMeasure.testAgainstNN_one] at h
  obtain ⟨μ',h'⟩ := weak_riesz ν (dense_cauchy ν h.cauchySeq (fun j => (ht (j+1)).cauchySeq))
  have he : μ'.testAgainstNN = μ.testAgainstNN := by
    apply dense_tests.equalizer μ'.testAgainstNN_lipschitz.continuous μ.testAgainstNN_lipschitz.continuous
    funext j
    exact tendsto_nhds_unique
      (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp h' (denseTest j)) (ht (j+1))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  rw [← he]
  exact FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp h' _

end Barrier

end Chart
end DiskDet.Sobolev

