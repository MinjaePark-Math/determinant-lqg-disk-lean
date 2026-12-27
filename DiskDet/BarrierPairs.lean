import DiskDet.BarrierSums
import DiskDet.ArcBound

/-! # The mass of close pairs after truncation -/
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

def pairs (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) (z y : Boundary) : ℝ≥0∞ :=
  if ‖z.val-y.val‖ ≤ delta l then G a b l n x z * G a b l n x y else 0

def closeMass (a b : ℝ) (l n : ℕ) (x : ℕ → ℝ) :=
  ∫⁻ z, ∫⁻ y, pairs a b l n x z y ∂arcLaw ∂arcLaw

theorem pairs_meas (a b : ℝ) (l n : ℕ) :
    Measurable (fun p : ((ℕ → ℝ) × Boundary) × Boundary => pairs a b l n p.1.1 p.1.2 p.2) := by
  have h : MeasurableSet {p : ((ℕ → ℝ) × Boundary) × Boundary |
      ‖p.1.2.val - p.2.val‖ ≤ delta l} := measurableSet_le (by fun_prop) measurable_const
  have hg := Gmeas a b l n
  exact Measurable.ite h ((hg.comp measurable_fst).mul
    (hg.comp (show Measurable (fun p : ((ℕ → ℝ) × Boundary) × Boundary => (p.1.1,p.2)) from (measurable_fst.comp measurable_fst).prodMk measurable_snd))) measurable_const

theorem close_meas (a b : ℝ) (l n : ℕ) : Measurable (closeMass a b l n) :=
  ((pairs_meas a b l n).lintegral_prod_right (ν := arcLaw)).lintegral_prod_right

def shell (a b : ℝ) (k : ℕ) (z : Boundary) : Boundary → ℝ≥0∞ :=
  (arc z (delta k)).indicator (fun _ => pairBound a b k)

theorem shell_meas (a b : ℝ) (k : ℕ) (z : Boundary) : Measurable (shell a b k z) :=
  measurable_const.indicator (measurable_arc _ _)

theorem shell_bound (a b : ℝ) (k : ℕ) (z : Boundary) :
    (∫⁻ y, shell a b k z y ∂arcLaw) ≤ pairTerm a b k := by
  rw [shell,lintegral_indicator (measurable_arc _ _),setLIntegral_const,pairTerm]
  exact mul_le_mul_of_nonneg_left (arc_bound z _) (zero_le _)

theorem pair_majorant {a : ℝ} (ha : 0 < a) (b : ℝ) {l n : ℕ} (hl : l ≤ n) (z y : Boundary) :
    (∫⁻ x, pairs a b l n x z y ∂Pstd) ≤ ∑' j, shell a b (j+l) z y := by
  unfold pairs
  by_cases hd : ‖z.val-y.val‖ ≤ delta l
  · simp only [if_pos hd]
    let P (i : ℕ) := ‖z.val-y.val‖ ≤ delta i
    let k := Nat.findGreatest P n
    have hk : k ≤ n := Nat.findGreatest_le _
    have hlk : l ≤ k := Nat.le_findGreatest hl hd
    have hb : ‖z.val - y.val‖ ≤ delta k := Nat.findGreatest_spec (P := P) hl hd
    have hs : delta (k+1) ≤ ‖z.val-y.val‖ ∨ n = k := by
      by_cases h : n = k
      · exact Or.inr h
      · exact Or.inl (le_of_not_ge (Nat.findGreatest_is_greatest (P := P)
          (show k < k+1 by omega) (by omega : k+1 ≤ n)))
    apply le_trans _ (ENNReal.le_tsum (f := fun j => shell a b (j+l) z y) (k-l))
    have hy : y ∈ arc z (delta k) := by
      change ‖y.val-z.val‖ ≤ _
      rw [norm_sub_rev]
      exact hb
    rw [Nat.sub_add_cancel hlk,shell,indicator_of_mem hy]
    exact G_pair ha hlk hk hb hs
  · simp [hd]

theorem close_mean {a : ℝ} (ha : 0 < a) (b : ℝ) {l n : ℕ} (hl : l ≤ n) :
    (∫⁻ x, closeMass a b l n x ∂Pstd) ≤ pairTail a b l := by
  have hm := pairs_meas a b l n
  unfold closeMass
  rw [lintegral_lintegral_swap (hm.lintegral_prod_right (ν := arcLaw)).aemeasurable]
  calc
    _ ≤ ∫⁻ _z, pairTail a b l ∂arcLaw := by
      apply lintegral_mono
      intro z
      have h : Measurable (fun p : (ℕ → ℝ) × Boundary => pairs a b l n p.1 z p.2) := by
        change Measurable ((fun p : ((ℕ → ℝ) × Boundary) × Boundary =>
          pairs a b l n p.1.1 p.1.2 p.2) ∘ (fun p : (ℕ → ℝ) × Boundary => ((p.1,z),p.2)))
        exact hm.comp (show Measurable (fun p : (ℕ → ℝ) × Boundary => ((p.1,z),p.2)) from
          (measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      dsimp only
      rw [lintegral_lintegral_swap (f := fun x y => pairs a b l n x z y) h.aemeasurable]
      apply le_trans (lintegral_mono (μ := arcLaw) (pair_majorant ha b hl z))
      rw [lintegral_tsum (fun j => (shell_meas a b (j+l) z).aemeasurable)]
      exact ENNReal.tsum_le_tsum fun j => shell_bound a b (j+l) z
    _ = _ := by simp

end Barrier

end Chart
end DiskDet.Sobolev

