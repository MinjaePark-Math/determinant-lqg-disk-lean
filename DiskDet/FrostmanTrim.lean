import DiskDet.FrostmanArcs
import DiskDet.FrostmanCost

/-! # Submeasures with simultaneous local bounds and controlled total loss -/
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

namespace Frostman

def light (a b d : ℝ) (l n : ℕ) (x : ℕ → ℝ) :=
  (⋃ j : ℕ, heavy a b d (j+l) n x)ᶜ

def trim (a b d : ℝ) (l n : ℕ) (x : ℕ → ℝ) : FiniteMeasure Boundary :=
  ⟨(cut a b l n x).restrict (light a b d l n x),inferInstance⟩

theorem trim_le (a b d : ℝ) (l n : ℕ) (x : ℕ → ℝ) :
    (trim a b d l n x : Measure Boundary) ≤ (approx a n x : Measure Boundary) :=
  Measure.restrict_le_self.trans (cut_le a b l n x)

theorem trim_cost (a b d : ℝ) (l n : ℕ) (x : ℕ → ℝ) :
    massAt a n x ≤ (trim a b d l n x : Measure Boundary) univ + cost a b d l n x := by
  let μ := cut a b l n x
  let H := ⋃ j : ℕ, heavy a b d (j+l) n x
  have h : μ H ≤ ∑' j : ℕ, charge a b d (j+l) n x :=
    (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j =>
      heavy_le a b d (Nat.le_add_left l j) n x)
  have ht : total a b l n x = μ univ := by
    unfold μ cut
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rfl
  have hb : μ univ ≤ μ Hᶜ + μ H := by
    simpa using (measure_union_le (μ := μ) Hᶜ H)
  change massAt a n x ≤ μ.restrict Hᶜ univ + _
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,cost,add_left_comm]
  exact (le_tsub_add : massAt a n x ≤ massAt a n x - total a b l n x + total a b l n x).trans
    (add_le_add le_rfl (ht.le.trans (hb.trans (add_le_add le_rfl h))))

theorem trim_ball (a b d : ℝ) {l k n : ℕ} (hl : l ≤ k) (hk : k ≤ n)
    (x : ℕ → ℝ) (z : Boundary) :
    (trim a b d l n x : Measure Boundary) (ball z (delta k / 2)) ≤ (price d k)⁻¹ := by
  let U := ball z (delta k / 2)
  let S := light a b d l n x
  change (cut a b l n x).restrict S U ≤ _
  rw [Measure.restrict_apply measurableSet_ball]
  rcases (U ∩ S).eq_empty_or_nonempty with he|⟨u,hu,hs⟩
  · change (cut a b l n x) (U ∩ S) ≤ _
    rw [he,measure_empty]
    exact zero_le _
  have h : u ∉ heavy a b d k n x := by
    intro hh
    exact hs (mem_iUnion.mpr ⟨k-l,by rwa [Nat.sub_add_cancel hl]⟩)
  rw [heavy,if_pos hk,mem_setOf_eq] at h
  apply le_trans _ (le_of_not_ge h)
  apply (Measure.le_iff'.mp (cut_mono a b hl n x) _).trans
  apply measure_mono
  intro v hv
  change ‖v.val-u.val‖ ≤ _
  rw [← dist_eq_norm,← Subtype.dist_eq]
  have hv' : dist v z < delta k / 2 := hv.1
  have hu' : dist u z < delta k / 2 := hu
  linarith [dist_triangle_right v u z]

end Frostman

end Barrier

end Chart
end DiskDet.Sobolev

