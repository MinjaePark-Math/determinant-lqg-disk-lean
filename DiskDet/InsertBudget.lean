import DiskDet.NormalizedCircle

/-! # The singular weight at one fixed boundary point -/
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

namespace Insert

open Thick Frostman

theorem choose_slope {a : ℝ} (ha : 0 < a) (ha' : a < 2) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ a^2/2 < 1 + ((a-b)/2)^2 := by
  have ht : Tendsto (fun b : ℝ => 1 + ((a-b)/2)^2) (𝓝[>] 0) (𝓝 (1 + ((a-0)/2)^2)) :=
    (show Continuous (fun b : ℝ => 1 + ((a-b)/2)^2) by fun_prop).continuousWithinAt
  have hp : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have hl : ∀ᶠ b : ℝ in 𝓝[>] 0, b < a := (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  exact (hp.and (hl.and (ht.eventually
    (lt_mem_nhds (show a^2/2 < 1 + ((a-0)/2)^2 by nlinarith))))).exists

theorem low_eventually {b : ℝ} (hb : 0 < b) (y : Boundary) :
    ∀ᵐ x ∂Pstd, ∀ᶠ k in atTop, x ∉ high b k y := by
  apply ae_eventually_notMem (s := fun k => high b k y)
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum fun k => high_bound hb k y)
  have h : hit b = fun k => ENNReal.ofReal (Real.exp (0 - b^2/4 * scale k)) := by
    funext k
    rw [hit,zero_sub,neg_mul]
  rw [h]
  exact series (by positivity : 0 < b^2/4) 0

theorem finite_price {a b p : ℝ} (hp : p < 1 + ((a-b)/2)^2) :
    (∑' k, price p k * (miss a b k * ENNReal.ofReal (delta k))) ≠ ⊤ := by
  have he (k : ℕ) : price p k * (miss a b k * ENNReal.ofReal (delta k)) =
      ENNReal.ofReal (Real.exp (a*((a-b)/2)*Real.log 3 - (1+((a-b)/2)^2-p)*scale k)) := by
    unfold price miss delta
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  exact series (by linarith : 0 < 1+((a-b)/2)^2-p) _

theorem finite_low {a b p : ℝ} (ha : 0 < a) (hab : b < a) (hp : p < 1 + ((a-b)/2)^2)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hm : Measurable (fun x => (C x : Measure Boundary)))
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun i => approx a (s i) x) atTop (𝓝 (C x)))
    (y : Boundary) :
    ∀ᵐ x ∂Pstd, (∑' k, price p k * missing C b k y x) ≠ ⊤ := by
  have h (k) : Measurable (fun x => price p k * missing C b k y x) :=
    measurable_const.mul (missing_meas hm b k y)
  have hi : (∫⁻ x, ∑' k, price p k * missing C b k y x ∂Pstd) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (h k).aemeasurable)]
    apply ne_top_of_le_ne_top (finite_price hp)
    apply ENNReal.tsum_le_tsum
    intro k
    rw [lintegral_const_mul _ (missing_meas hm b k y)]
    exact mul_le_mul_left' (missing_mean ha hab hs hl k y) _
  exact (ae_lt_top (Measurable.ennreal_tsum h) hi).mono fun _ h' => h'.ne

end Insert

end Barrier

end Chart
end DiskDet.Sobolev

