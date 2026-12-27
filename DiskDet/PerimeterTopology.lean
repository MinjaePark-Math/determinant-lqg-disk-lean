import DiskDet.RetainedLaw

/-! # Countable tests for finite perimeter measures -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
noncomputable section
namespace DiskDet.Sobolev.Change

open ModeChange ModeChange.TranslationTail Chart.Barrier
open Chart.Barrier.Shift
attribute [local instance] boundarySecondCountable boundaryBorel

namespace Retained
open SequenceLaw Gaussian Translation


open TopologicalSpace ThreePoint Forecast

private def tests (μ : FiniteMeasure BoundaryPoint) :=
  (μ.mass, fun j => μ.testAgainstNN (WeakCompactness.denseTest j))

private theorem tests_cont : Continuous tests := by
  refine FiniteMeasure.continuous_mass.prodMk (continuous_pi fun j => ?_)
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp
    (show Tendsto id (𝓝 μ) (𝓝 μ) from tendsto_id) _

private theorem inducing : IsInducing tests := by
  apply isInducing_iff_nhds.mpr
  intro μ
  refine le_antisymm tests_cont.continuousAt.le_comap ?_
  let l := comap tests (𝓝 (tests μ))
  change Tendsto id l (𝓝 μ)
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := μ.mass + 1
  have hc : 0 < C := by unfold C; positivity
  have hu : (μ.mass : ℝ) < C := by unfold C; linarith
  obtain ⟨j,hj⟩ := WeakCompactness.dense_tests.exists_dist_lt f
    (show 0 < ε/3 / C by positivity)
  let g := WeakCompactness.denseTest (X := BoundaryPoint) j
  have hr (ν : FiniteMeasure BoundaryPoint) (hv : (ν.mass : ℝ) < C) :
      dist (ν.testAgainstNN f) (ν.testAgainstNN g) < ε/3 := by
    apply lt_of_le_of_lt (ν.testAgainstNN_lipschitz.dist_le_mul f g)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hv.le dist_nonneg).trans_lt ((lt_div_iff₀ hc).mp hj)
  have h : Tendsto tests l (𝓝 (tests μ)) := tendsto_comap
  have hm := (continuous_fst.tendsto _).comp h
  have hm' := (continuous_snd.tendsto _).comp h
  have hmass : Tendsto (fun ν => (ν.mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hm
  have hh := tendsto_pi_nhds.mp hm' j
  filter_upwards [hmass.eventually (gt_mem_nhds hu),
    Metric.tendsto_nhds.mp hh (ε/3) (by positivity)] with ν hv hν
  change dist (ν.testAgainstNN g) (μ.testAgainstNN g) < ε/3 at hν
  change dist (ν.testAgainstNN f) (μ.testAgainstNN f) < ε
  apply (dist_triangle4 _ (ν.testAgainstNN g) (μ.testAgainstNN g) _).trans_lt
  rw [dist_comm (μ.testAgainstNN g)]
  linarith [hr ν hv,hr μ hu]

theorem perimeter_metric : MetrizableSpace Perimeter := by
  letI := inducing.pseudoMetrizableSpace
  exact inferInstanceAs (MetrizableSpace (FiniteMeasure BoundaryPoint))

theorem perimeter_countable : SecondCountableTopology Perimeter :=
  inducing.secondCountableTopology

theorem length_embedding {L : ℝ≥0} (hL : 0 < L) : MeasurableEmbedding (giveLength L) := by
  letI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  letI : CompactSpace (ProbabilityMeasure Boundary) := WeakCompactness.probability_compact
  let j : ProbabilityMeasure Boundary → Perimeter := fun ν => dilate L (forget (0,ν))
  have hinj : Function.Injective j := by
    intro ν ρ he
    change L • ν.toFiniteMeasure = L • ρ.toFiniteMeasure at he
    have h := congrArg (fun μ : FiniteMeasure BoundaryPoint => L⁻¹ • μ) he
    simp only [smul_smul,inv_mul_cancel₀ hL.ne',one_smul] at h
    apply ProbabilityMeasure.toMeasure_injective
    exact congrArg (fun μ : FiniteMeasure BoundaryPoint => (μ : Measure BoundaryPoint)) h
  have hc : Continuous j := (continuous_dilate L).comp ProbabilityMeasure.toFiniteMeasure_continuous
  exact (MeasurableEmbedding.id (α := H0)).prodMap (hc.isClosedEmbedding hinj).measurableEmbedding

end Retained

end DiskDet.Sobolev.Change

