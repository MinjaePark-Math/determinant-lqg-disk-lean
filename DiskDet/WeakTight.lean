import DiskDet.TightCompactness

/-! # Uniform finite covers for a weakly convergent sequence -/
open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
noncomputable section
namespace DiskDet.WeakCompactness

variable {X : Type} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

theorem cover_mass (P : ProbabilityMeasure X) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset X, P.toMeasure (⋃ x ∈ F, ball x r)ᶜ < δ := by
  obtain ⟨K,_,hK,h⟩ := MeasurableSet.univ.exists_isCompact_diff_lt
    (measure_ne_top P.toMeasure univ) hδ.ne'
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun x => ball x r) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hr⟩)
  refine ⟨F,lt_of_le_of_lt (measure_mono ?_) h⟩
  exact fun _ hx => ⟨mem_univ _,fun hk => hx (hF hk)⟩

variable {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}

theorem cover_uniform (h : Tendsto p atTop (𝓝 q)) {r : ℝ} (hr : 0 < r)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : Finset X, ∀ n, (p n).toMeasure (⋃ x ∈ F, ball x r)ᶜ < δ := by
  classical
  obtain ⟨F,hF⟩ := cover_mass q hr hδ
  have ho : IsOpen (⋃ x ∈ F, ball x r) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
    (lt_of_le_of_lt (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h ho.isClosed_compl) hF))
  choose G hG using fun n => cover_mass (p n) hr hδ
  refine ⟨F ∪ (Finset.range N).biUnion G,fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr
      (iUnion₂_mono' fun x hx => ⟨x,Finset.mem_union.mpr (.inl hx),Subset.rfl⟩))) (hN n hn)
  · exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr
      (iUnion₂_mono' fun x hx => ⟨x,Finset.mem_union.mpr (.inr
        (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (lt_of_not_ge hn),hx⟩)),Subset.rfl⟩))) (hG n)

theorem tight_sequence (h : Tendsto p atTop (𝓝 q)) :
    IsTightMeasureSet (range fun n => (p n).toMeasure) := by
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let r (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  choose F hF using fun n => cover_uniform h (r := r n) (by unfold r; positivity) (hδ n)
  let A (n : ℕ) := ⋃ x ∈ F n, closedBall x (r n)
  refine ⟨⋂ n, A n,isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,?_⟩,?_⟩
  · refine Metric.totallyBounded_iff.mpr fun t ht => ?_
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
    refine ⟨↑(F n),(F n).finite_toSet,(iInter_subset A n).trans ?_⟩
    exact iUnion₂_mono fun _ _ => closedBall_subset_ball hn
  · exact (isClosed_iInter fun _ => isClosed_biUnion_finset fun _ _ => isClosed_closedBall).isComplete
  · rintro _ ⟨m,rfl⟩
    rw [compl_iInter]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => ?_).trans hs.le)
    exact (measure_mono (compl_subset_compl.mpr
      (iUnion₂_mono fun _ _ => ball_subset_closedBall))).trans (hF n m).le

end DiskDet.WeakCompactness

