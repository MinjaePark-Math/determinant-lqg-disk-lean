import DiskDet.StarGaussian

/-! # Dividing the pair interactions among the stars at the marked and sampled points -/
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

namespace Star

variable {m : ℕ}

def rest (n : ℕ) (z : Fin m → Boundary) (i : Fin m) :=
  ∑ j, if j = i then 0 else A n (z i) (z j)

def star (k n : ℕ) (z : Fin m → Boundary) : Option (Fin m) → ℝ
  | none => ∑ i, A k root (z i)
  | some i => A k root (z i) + rest n z i

def constant (a : ℝ) (m : ℕ) := (m:ℝ)^2 * (a^2/4) * Real.log 6

def degree (a : ℝ) (m : ℕ) := a^2/4 * ((m:ℝ)+1)

theorem row_bound (a : ℝ) (n : ℕ) (z : Fin m → Boundary) (i : Fin m) :
    (∑ j, a/2 * (a/2) * K (V n (z i)) (V n (z j))) ≤
      a^2/2 * (scale n + rest n z i + m * Real.log 6) := by
  rw [← Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => diag_diff n z i j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold rest
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

theorem energy_le (a : ℝ) (k n : ℕ) (z : Fin m → Boundary) :
    energy a k n z ≤ constant a m + a^2/4 * ∑ i, star k n z i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row_bound a n z i)
  rw [energy,variance,constant,Fintype.sum_option]
  simp only [star,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h ⊢
  linarith only [h]

theorem max_star (a : ℝ) (k n : ℕ) (z : Fin m → Boundary) :
    E (energy a k n z) ≤ E (constant a m) * ∑ i, E (degree a m * star k n z i) := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (star k n z) Finset.univ_nonempty
  have h := Finset.sum_le_card_nsmul Finset.univ (star k n z) _ hmax
  rw [Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at h
  apply le_trans _ (mul_le_mul_left'
    (Finset.single_le_sum (f := fun j => E (degree a m * star k n z j)) (fun _ _ => zero_le _) hi) _)
  rw [← E_add,degree,mul_assoc (a^2/4)]
  exact E_mono ((energy_le a k n z).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))))

end Star

end Barrier

end Chart
end DiskDet.Sobolev

