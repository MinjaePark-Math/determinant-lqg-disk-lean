import DiskDet.UpperLiouville

/-! On the original two Gaussian sequences, the average subtracted in
the upper half-plane is the almost sure limit of literal angular integrals.
The same event works for the fields and the averages. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.Upper
open Sobolev Semicircle
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 110000


open GaussianSeries
local notation "Pstd" => Loops.coordinateLaw 1
local notation "G" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

def arcCoeff (x r : ℝ) (j : ℕ) := avg x r (HarmonicMass.mode j ∘ chart)

variable (x : ℝ) {r : ℝ} (hr : 0 < r)
include hr

theorem arc_summable : Summable (fun j => ‖arcCoeff x r j‖^2) := by
  simp only [arcCoeff, ← coord_mean x hr]
  exact coord_orthonormal.inner_products_summable _

theorem arc_series :
    meanVector x r = ∑' j, Series.mode (coord j) (arcCoeff x r j) := by
  let Z : G := meanVector x r - ∑' j, Series.mode (coord j) (arcCoeff x r j)
  have hz : Z ∈ firstChaos :=
    firstChaos.sub_mem (gaussianSpace_first (mean_mem x hr)) (series_first _)
  have hk : firstChaos ≤ LinearMap.ker (innerSL ℝ Z) := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker (innerSL ℝ Z))
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪Z,coord j⟫_ℝ = 0
    rw [real_inner_comm]
    unfold Z
    rw [inner_sub_right,coord_series_inner _ (arc_summable x hr),coord_mean x hr]
    exact sub_self _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪Z,Z⟫_ℝ = 0 from hk hz))

theorem arc_ae :
    ∀ᵐ a ∂Pstd, Tendsto (fun n => ∑ j ∈ Finset.range n, a j • arcCoeff x r j)
      atTop (𝓝 (meanVector x r a)) := by
  rw [arc_series x hr]
  exact Quenched.gaussian_partial_ae _ (arc_summable x hr)

theorem mode_good (j : ℕ) : Good x r (HarmonicMass.mode j ∘ chart) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le Real.pi_pos.le]
  intro θ hθ
  exact (((HarmonicMass.continuous_mode j).continuousAt.comp (chart_cont (arch_im x hr hθ))).comp
    (f := circleMap x r) (continuous_circleMap x r).continuousAt).continuousWithinAt

theorem poly_avg (a : ℕ → ℝ) (s : Finset ℕ) :
    Good x r (HarmonicEnergy.polynomial s a ∘ chart) ∧
      avg x r (HarmonicEnergy.polynomial s a ∘ chart) = ∑ j ∈ s, a j • arcCoeff x r j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Function.comp_def,HarmonicEnergy.polynomial,Finset.sum_empty,avg_const,and_true]
    exact good_const _ _ _
  | @insert i s hi ih =>
    have he : HarmonicEnergy.polynomial (insert i s) a ∘ chart =
        fun z => a i * (HarmonicMass.mode i ∘ chart) z +
          (HarmonicEnergy.polynomial s a ∘ chart) z := by
      funext z
      exact Finset.sum_insert hi
    rw [he,avg_add ((mode_good x hr i).mul _) ih.1,avg_mul,ih.2,Finset.sum_insert hi]
    exact ⟨((mode_good x hr i).mul _).add ih.1,rfl⟩

def polyImage (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, a j • harmonicImage j

theorem harmonic_joint :
    ∀ᵐ u ∂freeSource, Tendsto
      (fun n => (polyImage u.2 n,avg x r (HarmonicEnergy.polynomial (Finset.range n) u.2 ∘ chart)))
      atTop (𝓝 (freeHarmonic u,harmonicMean x r u)) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (arc_ae x hr),
    Measure.quasiMeasurePreserving_snd.ae HarmonicMass.gaussian_field_ae] with u ha he
  have ht := he.2.2.1.mapL observe
  simp only [map_smul] at ht
  simp_rw [fun s => (poly_avg x hr u.2 s).2]
  exact ht.tendsto_sum_nat.prodMk_nhds ha

end DiskDet.Upper
