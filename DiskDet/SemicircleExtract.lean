import DiskDet.SemicircleMeanCauchy
import DiskDet.SemicircleNormalized

/-! # A subsequence converging weakly almost surely on the original free field space -/
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding Barrier
local notation "Ω" => FreeSample
local notation "M₀" => FiniteMeasure Boundary
local instance : Nonempty Boundary := ⟨pole⟩
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

theorem select_readings_free (F : ℕ → ℕ → Ω → ℝ)
    (hF : ∀ j n, Measurable (F j n))
    (h : ∀ j, ∀ s t : ℕ → ℕ, Tendsto s atTop atTop → Tendsto t atTop atTop →
      Tendsto (fun i => ∫⁻ x, edist (F j (s i) x) (F j (t i) x) ∂freeSource) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂freeSource, ∀ j, CauchySeq (fun n => F j (s n) x) := by
  let D := fun j n m => ∫⁻ x, edist (F j n x) (F j m x) ∂freeSource
  choose N hN using fun k j => double_tail (D j) (h j) (ENNReal.ofReal (delta k))
    (ENNReal.ofReal_pos.mpr (delta_pos k))
  let M (k) := (Finset.range (k+1)).sup (N k)
  let s (n : ℕ) := n + (Finset.range (n+1)).sup M
  have hM (k : ℕ) : M k ≤ s k :=
    (Finset.le_sup (f := M) (Finset.mem_range.mpr (by omega : k < k+1))).trans
      (Nat.le_add_left _ _)
  have hs : StrictMono s := by
    intro i j hij
    have hsub : Finset.range (i+1) ⊆ Finset.range (j+1) := Finset.range_mono (by omega)
    exact Nat.add_lt_add_of_lt_of_le hij (Finset.sup_mono hsub)
  refine ⟨s,hs,ae_all_iff.mpr fun j => ?_⟩
  let d := fun k x => edist (F j (s (k+j)) x) (F j (s (k+1+j)) x)
  have hd (k) : (∫⁻ x, d k x ∂freeSource) ≤ ENNReal.ofReal (delta k) := by
    have hj : N (k+j) j ≤ s (k+j) :=
      (Finset.le_sup (f := N (k+j)) (Finset.mem_range.mpr (by omega : j < k+j+1))).trans
        (hM (k+j))
    exact (hN (k+j) j _ hj _ (hj.trans (hs.monotone (by omega : k+j ≤ k+1+j)))).trans
      (ENNReal.ofReal_le_ofReal (delta_anti (by omega)))
  have hm (k) : Measurable (d k) := (hF j _).edist (hF j _)
  have hfin : (∫⁻ x, ∑' k, d k x ∂freeSource) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hd).trans_lt
    simp only [delta]
    simpa using (lt_top_iff_ne_top.mpr (series (t := 1) one_pos 0))
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hfin] with x hx
  apply (cauchySeq_shift j).mp
  apply cauchySeq_of_summable_dist
  simpa only [d,edist_dist,ENNReal.toReal_ofReal dist_nonneg] using ENNReal.summable_toReal hx.ne

variable (B : SmoothBasis) {a : ℝ}

theorem delta_shrink : Tendsto delta atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall delta_pos⟩
  have hn : Tendsto (fun n => -scale n) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun b => ?_
    filter_upwards [Filter.tendsto_atTop.mp scale_top (-b)] with n hn
    linarith
  exact Real.tendsto_exp_atBot.comp hn

theorem wickReading_meas {r : ℝ} (hr : 0 < r) (a : ℝ) (f : BTest) :
    Measurable (wickReading B a r (asTest f)) :=
  ((Measure.measurable_lintegral (asTest_meas f)).comp (wickCircle_meas B hr a)).ennreal_toReal

theorem wickReading_eq (a r : ℝ) (x : Ω) (f : BTest) :
    wickReading B a r (asTest f) x = ((wickCircle B a r x).testAgainstNN f : ℝ) := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.testAgainstNN_coe_eq]
  rfl

theorem extract_wick (ha : 0 < a) (ha' : a < 2) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂freeSource, ∃ μ : FiniteMeasure Boundary,
      Tendsto (fun n => wickCircle B a (delta (s n)) x) atTop (𝓝 μ) := by
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j n => wickReading B a (delta n) (asTest (g j))
  have hm (j n) : Measurable (F j n) := wickReading_meas B (delta_pos n) a (g j)
  obtain ⟨s,hs,h⟩ := select_readings_free F hm (fun j _ _ h1 h2 =>
    wickReading_cauchy B ha ha' (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z)) (delta_shrink.comp h1) (delta_shrink.comp h2))
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with x hx
  let ν := fun n => wickCircle B a (delta (s n)) x
  have hh (j) : CauchySeq (fun n => (ν n).testAgainstNN (g j)) := by
    have h' := Metric.cauchySeq_iff.mp (hx j)
    apply Metric.cauchySeq_iff.mpr
    simpa only [F,wickReading_eq,ν,Real.dist_eq,NNReal.dist_eq] using h'
  have hd (j) : CauchySeq (fun n => (ν n).testAgainstNN (sampleTest j)) := by
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (hh j)
    simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
    exact (hy.const_smul (c j)).cauchySeq
  have hmass := hd 0
  simp only [sampleTest,FiniteMeasure.testAgainstNN_one] at hmass
  exact weak_riesz ν (dense_cauchy ν hmass (fun j => hd (j+1)))

end DiskDet.Semicircle
end
