import DiskDet.ChartTilt

/-! # The tilted harmonic law as an equality of H⁻¹-valued laws

The probability measures are first compared on a dense sequence of
points. On the conull set of continuous representatives these points
determine the integrals against every disk test.
-/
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

theorem corrected_law (q : ℝ) :
    (c.tilted q).map (c.corrected q) = (Pstd).map harmonicDistribution := by
  letI : Nonempty D := ⟨c.pole⟩
  let z : ℕ → D := TopologicalSpace.denseSeq D
  let f := fun x n => c.recenter x (z n) + q * K (z n) c.a
  let g := fun x n => pointValue (z n) (harmonicDistribution x)
  have hf : Measurable f := measurable_pi_lambda _ fun n =>
    (c.measurable_recenter (z n)).add measurable_const
  have hg : Measurable g := measurable_pi_lambda _ fun n =>
    (measurable_pointValue _).comp measurable_harmonicDistribution
  have ht : c.tilted q ≪ Pstd := withDensity_absolutelyContinuous _ _
  have hgood := ht.ae_le (c.corrected_path q)
  have ho := harmonic_represents.and harmonic_path_ae
  refine law_of_observations hf hg (c.measurable_corrected q) measurable_harmonicDistribution
    (fun I => c.shifted_finite q (fun i : I => z i)) hgood ho ?_
  intro x y hx hy he
  have hd : DenseRange z := TopologicalSpace.denseRange_denseSeq D
  have hc : ContinuousOn (field y) D := fun w hw =>
    (hy.1.2.1 w hw).1.continuousAt.continuousWithinAt
  have he' : (fun w : D => c.transformed q x w) = (fun w : D => field y w) := by
    apply hd.equalizer (continuousOn_iff_continuous_restrict.mp hx.2.1)
      (continuousOn_iff_continuous_restrict.mp hc)
    funext i
    exact (hx.2.2 (z i)).trans ((congrFun he i).trans (congrFun hy.2 (z i)))
  apply eq_by_tests
  intro t
  rw [hx.1 t,hy.1.1 t]
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  exact congrArg (· * t.val w) (congrFun he' ⟨w,hw⟩)

theorem tilted_probability (q : ℝ) : IsProbabilityMeasure (c.tilted q) := by
  have h := congrArg (fun μ : Measure H0 => μ Set.univ) (c.corrected_law q)
  simp only [Measure.map_apply (c.measurable_corrected q) MeasurableSet.univ,
    Measure.map_apply measurable_harmonicDistribution MeasurableSet.univ,preimage_univ,
    measure_univ] at h
  exact ⟨h⟩

end Chart
end DiskDet.Sobolev

