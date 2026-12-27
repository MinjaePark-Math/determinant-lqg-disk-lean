import DiskDet.TestDiagonal

/-! # Almost sure subsequential weak convergence on the boundary -/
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

def sampleTest : ℕ → BTest
  | 0 => 1
  | n+1 => denseTest n

theorem normalize_test (f : BTest) :
    ∃ c : ℝ≥0, ∃ g : BTest, (∀ z, g z ≤ 1) ∧ f = c • g := by
  let c := nndist f 0 + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,c⁻¹ • f,fun z => ?_,(smul_inv_smul₀ hc.ne' f).symm⟩
  have h : f z ≤ nndist f 0 := by
    have he := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) z
    rw [← NNReal.coe_le_coe]
    simpa [NNReal.dist_eq] using he
  change c⁻¹ * f z ≤ 1
  rw [inv_mul_le_iff₀ hc,mul_one]
  exact h.trans le_self_add

def asTest (f : BTest) (z : Boundary) : ℝ≥0∞ := f z

theorem asTest_meas (f : BTest) : Measurable (asTest f) :=
  f.continuous.measurable.coe_nnreal_ennreal

theorem reading_eq (a : ℝ) (n : ℕ) (x : ℕ → ℝ) (f : BTest) :
    reading a n (asTest f) x = ((approx a n x).testAgainstNN f : ℝ) := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.testAgainstNN_coe_eq]
  rfl

theorem extract_weak {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂Pstd, ∃ μ : FiniteMeasure Boundary,
      Tendsto (fun n => approx a (s n) x) atTop (𝓝 μ) := by
  choose c g hg he using fun j => normalize_test (sampleTest j)
  let F := fun j n => reading a n (asTest (g j))
  have hm (j n) : Measurable (F j n) := (raw_meas a n (asTest_meas (g j))).ennreal_toReal
  obtain ⟨s,hs,h⟩ := select_readings F hm (fun j _ _ h1 h2 =>
    mean_cauchy ha ha' (asTest_meas (g j)) (fun z => ENNReal.coe_le_one_iff.mpr (hg j z)) h1 h2)
  refine ⟨s,hs,?_⟩
  filter_upwards [h] with x hx
  let ν := fun n => approx a (s n) x
  have hh (j) : CauchySeq (fun n => (ν n).testAgainstNN (g j)) := by
    have h' := Metric.cauchySeq_iff.mp (hx j)
    apply Metric.cauchySeq_iff.mpr
    simpa only [F,reading_eq,ν,Real.dist_eq,NNReal.dist_eq] using h'
  have hd (j) : CauchySeq (fun n => (ν n).testAgainstNN (sampleTest j)) := by
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (hh j)
    simp_rw [he j,FiniteMeasure.testAgainstNN_smul]
    exact (hy.const_smul (c j)).cauchySeq
  have hmass := hd 0
  simp only [sampleTest,FiniteMeasure.testAgainstNN_one] at hmass
  exact weak_riesz ν (dense_cauchy ν hmass (fun j => hd (j+1)))

end Barrier

end Chart
end DiskDet.Sobolev

