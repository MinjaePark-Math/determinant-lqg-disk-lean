import DiskDet.RadialAlignment

/-! # Subcritical circle chaos along all positive integer logarithmic scales

The weak limit is a Borel function of the independent Gaussian coordinates.
The convergence uses the subsequence definition in CriticalLength. No
identification with semicircle averages is used or asserted here.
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

open UniformEmbedding ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

theorem prob_of_subsequence {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    CriticalLength.InProbability Pstd (approx a) C := by
  intro u hu
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j n x => edist (reading a (u n) (asTest (g j)) x)
    (reading a (s n) (asTest (g j)) x)
  have hm (j n) : Measurable (F j n) :=
    (raw_meas a _ (asTest_meas (g j))).ennreal_toReal.edist
      (raw_meas a _ (asTest_meas (g j))).ennreal_toReal
  obtain ⟨v,hv,h⟩ := common_zero F hm (fun j =>
    mean_cauchy ha ha' (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z))
      hu.tendsto_atTop hs)
  refine ⟨v,hv,?_⟩
  filter_upwards [h,hl] with x hx hc
  apply dense_limit
  intro j
  simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
  have htest := (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hc (g j)).comp
    hv.tendsto_atTop
  have hlim : Tendsto (fun i => (approx a (u (v i)) x).testAgainstNN (g j)) atTop
      (𝓝 ((C x).testAgainstNN (g j))) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h2 := tendsto_iff_dist_tendsto_zero.mp (NNReal.tendsto_coe.mpr htest)
    have h1 := hx j
    simp only [F,reading_eq] at h1
    have hr := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h1
    simp only [Function.comp_def,edist_dist,ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_zero] at hr
    have hh := hr.add h2
    rw [zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => dist_nonneg) (fun i => dist_triangle _ _ _)
  exact hlim.const_smul (c j)

theorem subcritical_circle {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ C : (ℕ → ℝ) → FiniteMeasure Boundary,
      Measurable (fun x => (C x : Measure Boundary)) ∧
      CriticalLength.InProbability Pstd (approx a) C ∧
      (∫⁻ x, (C x : Measure Boundary) univ ∂Pstd) = 1 ∧
      ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ := by
  obtain ⟨s,C,hs,hm,hl,he,hf⟩ := subcritical_exists ha ha'
  exact ⟨C,hm,prob_of_subsequence ha ha' hs.tendsto_atTop hl,he,hf⟩

end Barrier

end Chart
end DiskDet.Sobolev

