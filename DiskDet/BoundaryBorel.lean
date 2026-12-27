import DiskDet.TranslationTail
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurability of weak convergence on the boundary law space -/

open MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal BoundedContinuousFunction
namespace DiskDet.ModeChange.TranslationTail
noncomputable section

private def tests := TopologicalSpace.denseSeq C(Boundary, ℝ)

private def samples (μ : ProbabilityMeasure Boundary) (j : ℕ) : ℝ :=
  ∫ x, tests j x ∂μ.toMeasure

private theorem integral_bound (μ : ProbabilityMeasure Boundary)
    (f g : C(Boundary, ℝ)) :
    dist (∫ x, f x ∂μ.toMeasure) (∫ x, g x ∂μ.toMeasure) ≤ dist f g := by
  have hi : Integrable (⇑f) μ.toMeasure :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  have hj : Integrable (⇑g) μ.toMeasure :=
    (BoundedContinuousFunction.mkOfCompact g).integrable _
  rw [dist_eq_norm, ← integral_sub hi hj]
  have h : ∀ x, ‖f x - g x‖ ≤ dist f g := fun x => by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist x
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all μ.toMeasure h)

private theorem samples_continuous : Continuous samples := by
  apply continuous_pi
  exact fun j => ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact (tests j))

private theorem samples_inducing : IsInducing samples := by
  apply isInducing_iff_nhds.mpr
  intro μ
  refine le_antisymm (samples_continuous.continuousAt.le_comap) ?_
  let l := comap samples (𝓝 (samples μ))
  change Tendsto id l (𝓝 μ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : DenseRange tests := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨j, hj⟩ := hd.exists_dist_lt f.toContinuousMap (by linarith : 0 < ε/3)
  have h : Tendsto samples l (𝓝 (samples μ)) := tendsto_comap
  have hh := tendsto_pi_nhds.mp h j
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/3) (by linarith)] with ν hν
  change dist (∫ x, f.toContinuousMap x ∂ν.toMeasure)
    (∫ x, f.toContinuousMap x ∂μ.toMeasure) < ε
  have h₁ : dist (∫ x, f.toContinuousMap x ∂ν.toMeasure) (samples ν j) < ε/3 :=
    (integral_bound ν _ _).trans_lt hj
  have h₂ : dist (∫ x, f.toContinuousMap x ∂μ.toMeasure) (samples μ j) < ε/3 :=
    (integral_bound μ _ _).trans_lt hj
  exact (dist_triangle4 _ (samples ν j) (samples μ j) _).trans_lt (by
    rw [dist_comm (samples μ j)]
    linarith)

/-- The weak topology is induced by countably many integrals. -/
theorem boundarySecondCountable : SecondCountableTopology (ProbabilityMeasure Boundary) :=
  samples_inducing.secondCountableTopology

private def readLaw : Kernel (ProbabilityMeasure Boundary) Boundary :=
  ⟨fun μ => μ.toMeasure, measurable_subtype_coe⟩

private theorem samples_measurable : Measurable samples := by
  apply measurable_pi_lambda
  intro j
  exact ((tests j).continuous.stronglyMeasurable.integral_kernel (κ := readLaw)).measurable

private theorem borel_le_giry :
    borel (ProbabilityMeasure Boundary) ≤
      (inferInstance : MeasurableSpace (ProbabilityMeasure Boundary)) := by
  calc
    _ = MeasurableSpace.comap samples (borel (ℕ → ℝ)) := by
      rw [← borel_comap, ← samples_inducing.eq_induced]
    _ ≤ _ := by
      rw [← BorelSpace.measurable_eq]
      exact measurable_iff_comap_le.mp samples_measurable

private theorem giry_le_borel :
    (inferInstance : MeasurableSpace (ProbabilityMeasure Boundary)) ≤
      borel (ProbabilityMeasure Boundary) := by
  change MeasurableSpace.comap (fun μ : ProbabilityMeasure Boundary => μ.toMeasure)
    (inferInstance : MeasurableSpace (Measure Boundary)) ≤ _
  rw [← measurable_iff_comap_le]
  letI : MeasurableSpace (ProbabilityMeasure Boundary) := borel _
  letI : BorelSpace (ProbabilityMeasure Boundary) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := Boundary)) isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iff_le_liminf.mpr fun μ =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (μ := μ) tendsto_id hs

/-- The inherited evaluation σ-algebra agrees with the weak Borel sets. -/
theorem boundaryBorel : BorelSpace (ProbabilityMeasure Boundary) :=
  ⟨le_antisymm giry_le_borel borel_le_giry⟩

end
end DiskDet.ModeChange.TranslationTail
