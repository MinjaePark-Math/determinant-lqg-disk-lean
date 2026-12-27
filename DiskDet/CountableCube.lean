import DiskDet.BoundaryBorel

/-! # A compact metrizable target for the tightness argument -/
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 950000
noncomputable section
namespace DiskDet.WeakCompactness

abbrev Cube := ℕ → ℝ≥0∞

open Metric

variable {X : Type} [MetricSpace X] [SecondCountableTopology X] [Nonempty X]

def distances (x : X) (j : ℕ) := ENNReal.ofReal (dist x (denseSeq X j))

theorem distances_cont : Continuous (distances (X := X)) :=
  continuous_pi fun _ => ENNReal.continuous_ofReal.comp (continuous_id.dist continuous_const)

theorem distances_embedding : IsEmbedding (distances (X := X)) := by
  have hi : IsInducing (distances (X := X)) := by
    apply isInducing_iff_nhds.mpr
    intro x
    refine le_antisymm (distances_cont.continuousAt.le_comap) ?_
    change Tendsto id (comap distances (𝓝 (distances x))) (𝓝 x)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := (denseRange_denseSeq X).exists_dist_lt x (half_pos hε)
    have h : distances x j < ENNReal.ofReal (ε/2) :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr hj
    have ht : Tendsto (distances (X := X)) (comap distances (𝓝 (distances x)))
        (𝓝 (distances x)) := tendsto_comap
    filter_upwards [((tendsto_pi_nhds.mp ht) j).eventually (gt_mem_nhds h)] with y hy
    have hd := (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hy
    change dist y x < ε
    linarith [dist_triangle_right y x (denseSeq X j)]
  exact hi.isEmbedding

theorem open_test {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {p : ℕ → ProbabilityMeasure Y} {q : ProbabilityMeasure Y}
    (h : ∀ G, IsOpen G → q.toMeasure G ≤ liminf (fun i => (p i).toMeasure G) atTop) :
    Tendsto p atTop (𝓝 q) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro G hG
  have aux : ENNReal.ofNNReal (liminf (fun i => p i G) atTop) =
      liminf (ENNReal.ofNNReal ∘ fun i => p i G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono (p · G) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  rw [← ENNReal.coe_le_coe,aux,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  simpa only [Function.comp_def,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    (show _ ≤ liminf (fun i => (p i).toMeasure G) atTop from h G hG)

end DiskDet.WeakCompactness

