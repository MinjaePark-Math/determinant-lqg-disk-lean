import DiskDet.RealRadiusCauchy

/-! # Subcritical radial circle chaos along every sequence r → 1

This is the radial regularization in equation (chaos). The probability
space is the independent Gaussian Fourier sequence. A single random
measure works for every sequence of radii, without a monotonicity
condition and without an assumed limit or a support hypothesis.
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

namespace Arbitrary

theorem reading_eq (a : ℝ) (n : Radius) (x : ℕ → ℝ) (f : BTest) :
    reading a n (asTest f) x = ((law a n x).testAgainstNN f : ℝ) := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.testAgainstNN_coe_eq]
  rfl

theorem arbitrary_sequence {a : ℝ} (ha : 0 < a) (ha' : a < 2)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x))) :
    ∀ r : ℕ → Radius, nearOne r → CriticalLength.InProbability Pstd (fun i => law a (r i)) C := by
  intro r hr u hu
  unfold nearOne at hr
  have h1 : nearOne (r ∘ u) := by exact hr.comp hu.tendsto_atTop
  have h2 : nearOne (tick ∘ s) := R_top.comp hs
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j n x => edist (reading a ((r ∘ u) n) (asTest (g j)) x)
    (reading a ((tick ∘ s) n) (asTest (g j)) x)
  have hm (j n) : Measurable (F j n) :=
    (raw_meas a _ (asTest_meas (g j))).ennreal_toReal.edist
      (raw_meas a _ (asTest_meas (g j))).ennreal_toReal
  obtain ⟨v,hv,h⟩ := common_zero F hm (fun j =>
    mean_cauchy ha ha' (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z))
      h1 h2)
  refine ⟨v,hv,?_⟩
  filter_upwards [h,hl] with x hx hc
  apply dense_limit
  intro j
  simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
  have htest := (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hc (g j)).comp
    hv.tendsto_atTop
  have hlim : Tendsto (fun i => (law a (r (u (v i))) x).testAgainstNN (g j)) atTop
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


end Arbitrary

theorem radial_chaos {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ C : (ℕ → ℝ) → FiniteMeasure Boundary,
      Measurable (fun x => (C x : Measure Boundary)) ∧
      (∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1), Tendsto r atTop (𝓝 1) →
        CriticalLength.InProbability Pstd
          (fun i => radialMeasure arcLaw a (hr i).1 (hr i).2) C) ∧
      (Pstd).bind (fun x => (C x : Measure Boundary)) = arcLaw ∧
      (∫⁻ x, (C x : Measure Boundary) univ ∂Pstd) = 1 ∧
      ∀ᵐ x ∂Pstd, (C x : Measure Boundary).support = univ := by
  obtain ⟨s,C,hs,hm,hl,he,hf⟩ := subcritical_exists ha ha'
  refine ⟨C,hm,fun r hr ht => ?_,intensity ha ha' hs.tendsto_atTop hm hl,he,hf⟩
  exact Arbitrary.arbitrary_sequence ha ha' hs.tendsto_atTop hl
    (fun i => ⟨r i,hr i⟩) ht

end Barrier

end Chart
end DiskDet.Sobolev

