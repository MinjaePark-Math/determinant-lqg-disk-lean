import DiskDet.CompactRiesz
import DiskDet.BoundaryBorel

/-! # Compactness of probability laws on compact second countable spaces -/
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 950000
noncomputable section
namespace DiskDet.WeakCompactness

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem extract (p : ℕ → ProbabilityMeasure X) :
    ∃ q : ProbabilityMeasure X, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (p ∘ s) atTop (𝓝 q) := by
  let ν (n) := (p n).toFiniteMeasure
  let T (n j : ℕ) := (ν n).testAgainstNN (denseTest j)
  have hb (n j : ℕ) : T n j ≤ nndist (denseTest (X := X) j) 0 := by
    have h := (p n).testAgainstNN_lipschitz.dist_le_mul (denseTest j) 0
    rw [NNReal.coe_one,one_mul] at h
    rw [← NNReal.coe_le_coe]
    simpa [T,ν,NNReal.dist_eq,Real.norm_eq_abs] using h
  let c (j) := nndist (denseTest (X := X) j) 0
  have ht : IsCompact (Icc (0 : ℕ → ℝ≥0) c) := isCompact_Icc
  obtain ⟨v,_,s,hs,h⟩ := ht.tendsto_subseq (x := T) (fun n => ⟨fun _ => zero_le _,hb n⟩)
  have hd (j : ℕ) := (tendsto_pi_nhds.mp h j).cauchySeq
  have hc : CauchySeq (fun n => ((ν ∘ s) n).mass) := by
    simp only [ν,Function.comp_apply,ProbabilityMeasure.mass_toFiniteMeasure]
    exact cauchySeq_const _
  obtain ⟨N,hN⟩ := weak_riesz (ν ∘ s) (dense_cauchy _ hc hd)
  have hm := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hN 1
  have hu : (N : Measure X) univ = 1 := by
    simp [ν] at hm
    exact hm.symm
  let q : ProbabilityMeasure X := ⟨(N : Measure X),⟨hu⟩⟩
  exact ⟨q,s,hs,(ProbabilityMeasure.toFiniteMeasure_isEmbedding X).tendsto_nhds_iff.mpr hN⟩

theorem probability_compact [MetrizableSpace (ProbabilityMeasure X)] : CompactSpace (ProbabilityMeasure X) := by
  have hs : IsSeqCompact (univ : Set (ProbabilityMeasure X)) := by
    intro p _
    obtain ⟨q,s,hs,h⟩ := extract p
    exact ⟨q,mem_univ _,s,hs,h⟩
  letI := metrizableSpaceMetric (ProbabilityMeasure X)
  exact ⟨hs.isCompact⟩

end DiskDet.WeakCompactness

