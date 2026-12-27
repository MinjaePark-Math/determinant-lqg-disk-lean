import DiskDet.StripContinuousStay

/-! The uniform survival estimate also controls bounded tests of the restarted path. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

variable {G H : Motion → ℝ≥0∞}

variable {μ : Measure Motion} [IsProbabilityMeasure μ] {D E : Set Motion}

def testMass (μ : Measure Motion) (G : Motion → ℝ≥0∞) (D : Set Motion) :=
  (∫⁻ f in D, G f ∂μ).toReal

theorem test_bound (hg : ∀ f, G f ≤ 1) (μ : Measure Motion) (D : Set Motion) :
    (∫⁻ f in D, G f ∂μ) ≤ μ D :=
  (lintegral_mono hg).trans_eq (setLIntegral_one D)

theorem test_ne (hg : ∀ f, G f ≤ 1) (D : Set Motion) :
    (∫⁻ f in D, G f ∂μ) ≠ ∞ :=
  ((test_bound hg μ D).trans_lt (measure_lt_top _ _)).ne

theorem test_dist (hg : ∀ f, G f ≤ 1) (hd : MeasurableSet D) (h : D ⊆ E) :
    dist (testMass μ G D) (testMass μ G E) ≤ dist (μ.real D) (μ.real E) := by
  have hm : (∫⁻ f in D, G f ∂μ) ≤ ∫⁻ f in E, G f ∂μ :=
    lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl
  have hb : testMass μ G D ≤ testMass μ G E := ENNReal.toReal_mono (test_ne hg E) hm
  have he : testMass μ G E = testMass μ G (E \ D) + testMass μ G D := by
    unfold testMass
    have hh : E \ D ∪ D = E := by
      ext z
      change (z ∈ E ∧ z ∉ D ∨ z ∈ D) ↔ z ∈ E
      exact ⟨fun he => he.elim And.left (fun hd => h hd),fun he => by tauto⟩
    conv_lhs => rw [← hh,lintegral_union hd (show Disjoint (E \ D) D from
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2 h₂),
      ENNReal.toReal_add (test_ne hg _) (test_ne hg _)]
  have hi : testMass μ G (E \ D) ≤ μ.real (E \ D) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (test_bound hg _ _)
  rw [measureReal_diff h hd] at hi
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hb),
    abs_of_nonpos (sub_nonpos.mpr (measureReal_mono h))]
  linarith

def reward (a : ℝ) (G : Motion → ℝ≥0∞) (x : ℝ) :=
  testMass (process A a) G (stay x)

theorem reward_cont (ha : a ∈ Ioo (0:ℝ) 2) (hg : ∀ f, G f ≤ 1) :
    Continuous (reward A a G) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp (remain_cont A ha) x ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  rcases le_total y x with he|he
  · exact lt_of_le_of_lt (test_dist hg (stay_closed _).measurableSet (stay_mono he)) (h _ hy)
  rw [dist_comm]
  exact lt_of_le_of_lt (test_dist hg (stay_closed _).measurableSet (stay_mono he))
    ((dist_comm _ _).trans_lt (h _ hy))

theorem reward_uniform (ha : a ∈ Ioo (0:ℝ) 2) (hg : ∀ f, G f ≤ 1) :
    TendstoUniformly (fun n x => testMass (process A a) G (safe n x)) (reward A a G) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (full_uniform A ha) ε hε] with n hn x
  exact lt_of_le_of_lt (test_dist hg (stay_closed _).measurableSet (stay_sub n x)) (hn x)

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
