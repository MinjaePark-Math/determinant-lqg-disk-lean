import DiskDet.VaryingProjection

/-! # From almost sure approximation on the target to probability bounds -/
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 950000
noncomputable section
namespace DiskDet.WeakCompactness

theorem tail {X Y : Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (μ : Measure X) [IsFiniteMeasure μ]
    {f : ℕ × ℕ → X → Y} (hf : ∀ n, Measurable (f n)) {g : X → Y} (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => μ {x | r ≤ dist (f i x) (g x)}) atTop (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro s hs
  let A := fun n => {x | r ≤ dist (f (s n) x) (g x)}
  have hm (n) : MeasurableSet (A n) := measurableSet_le measurable_const ((hf _).dist hg)
  let F := fun n => (A n).indicator (fun _ => (1 : ℝ≥0∞))
  have hi (n) : Measurable (F n) := measurable_const.indicator (hm n)
  have hlt : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp (hx.comp hs) r hr] with n hn
    exact (indicator_of_notMem (show x ∉ A n from not_le.mpr hn) _).symm
  have ht := tendsto_lintegral_of_dominated_convergence (fun _ => 1) hi
    (fun n => ae_of_all μ fun x => indicator_le_self _ _ _) (by simp) hlt
  simpa only [F,lintegral_indicator (hm _),setLIntegral_const,one_mul,lintegral_zero] using ht

end DiskDet.WeakCompactness

