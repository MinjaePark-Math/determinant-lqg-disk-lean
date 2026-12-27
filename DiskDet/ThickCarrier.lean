import DiskDet.ThickMass
import DiskDet.ThickSums

/-! # Eventually covered points carry all the mass -/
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

namespace Thick

open scoped Classical

def kept (b : ℝ) (x : ℕ → ℝ) (k : ℕ) (i : Fin (count k)) :=
  if x ∈ high b k (center k i) then cell k (center k i) else ∅

def chosen (b : ℝ) (x : ℕ → ℝ) (k : ℕ) := ⋃ i, kept b x k i

def carrier (b : ℝ) (x : ℕ → ℝ) := ⋃ l : ℕ, ⋂ k ≥ l, chosen b x k

theorem carrier_meas (b : ℝ) (x : ℕ → ℝ) : MeasurableSet (carrier b x) := by
  apply MeasurableSet.iUnion
  intro l
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iUnion
  intro i
  unfold kept
  split
  · exact measurableSet_ball
  · exact MeasurableSet.empty

theorem failure_le (C : (ℕ → ℝ) → FiniteMeasure Boundary) (b : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    (C x : Measure Boundary) (chosen b x k)ᶜ ≤ ∑ i, missing C b k (center k i) x := by
  let U (i : Fin (count k)) := cell k (center k i) ∩ (chosen b x k)ᶜ
  have hu : (chosen b x k)ᶜ ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i,hi⟩ := cover k z
    exact mem_iUnion.mpr ⟨i,hi,hz⟩
  apply ((measure_mono hu).trans (measure_iUnion_fintype_le _ U)).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : x ∈ high b k (center k i)
  · have he : U i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact hz.2 (mem_iUnion.mpr ⟨i,by rw [kept,if_pos h]; exact hz.1⟩)
    rw [he,measure_empty]
    exact zero_le _
  · rw [missing,indicator_of_mem (mem_compl h)]
    exact measure_mono inter_subset_left

theorem full {a b : ℝ} (ha : 0 < a) (hab : b < a)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ᵐ x ∂Pstd, (C x : Measure Boundary) (carrier b x)ᶜ = 0 := by
  have h := finite_series (f := fun k i => missing C b k (center k i))
    (fun k i => missing_meas hm b k _) (fun k i => missing_mean ha hab hs hl k _)
    (miss_sum hab)
  filter_upwards [h] with x hx
  have hfin : (∑' k, (C x : Measure Boundary) (chosen b x k)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top hx (ENNReal.tsum_le_tsum (failure_le C b x))
  change ∀ᵐ z ∂(C x : Measure Boundary), z ∈ carrier b x
  filter_upwards [ae_eventually_notMem hfin] with z hz
  obtain ⟨l,hl'⟩ := eventually_atTop.mp hz
  exact mem_iUnion.mpr ⟨l,mem_iInter₂.mpr fun k hk => by simpa using hl' k hk⟩

end Thick

end Barrier

end Chart
end DiskDet.Sobolev

