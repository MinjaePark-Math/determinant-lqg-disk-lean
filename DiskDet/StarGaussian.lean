import DiskDet.StarKernel
import DiskDet.StarProduct

/-! # Exact Gaussian integral of any finite product of inserted radial weights -/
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

def Y (a : ℝ) (k n : ℕ) (x : ℕ → ℝ) (z : Boundary) :=
  a/2 * X n x z - a^2/4 * scale n + a^2/2 * A k root z

def variance (a : ℝ) (n : ℕ) (z : Fin m → Boundary) :=
  ∑ i, ∑ j, (a/2) * (a/2) * K (V n (z i)) (V n (z j))

def energy (a : ℝ) (k n : ℕ) (z : Fin m → Boundary) :=
  variance a n z / 2 + ∑ i, (-a^2/4 * scale n + a^2/2 * A k root (z i))

theorem gaussian_moment (a : ℝ) (k n : ℕ) (z : Fin m → Boundary) :
    (∫⁻ x, E (∑ i, Y a k n x (z i)) ∂Pstd) = E (energy a k n z) := by
  let p (i : Fin m) := (V n (z i)).val
  let q (_ : Fin m) := a/2
  let L (x : ℕ → ℝ) := ∑ i, q i * X n x (z i)
  let t := variance a n z / 2
  have hz (i : Fin m) (_ : i ∈ Finset.univ) : ‖p i‖ < 1 :=
    mem_ball_zero_iff.mp (V n (z i)).property
  have he : (∑ i, ∑ j, q i * q j * K (p i) (p j)) = 2 * t := by
    unfold t variance p q
    ring
  have h := linear_variance _ q p hz
  rw [he] at h
  have ht : 0 ≤ t := by linarith [hasSum_le (fun _ => sq_nonneg _) hasSum_zero h]
  have hL : (Pstd).map L = gaussianReal 0 (2*t).toNNReal := by
    rw [← he,← field_linear_gaussian _ q p hz]
    apply Measure.map_congr
    filter_upwards [clean_ae] with x hx
    simp only [L,p,X,fourier,V,hx]
  have hW (x : ℕ → ℝ) : Real.exp (∑ i, Y a k n x (z i)) =
      Real.exp (energy a k n z) * weight 2 t (L x) := by
    rw [weight,← Real.exp_add,energy]
    congr 1
    have hu : (∑ i, Y a k n x (z i)) = L x +
        ∑ i, (-a^2/4 * scale n + a^2/2 * A k root (z i)) := by
      unfold L q
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold Y
      ring
    rw [hu]
    unfold t
    ring
  simp_rw [E,hW, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mean_weight ht hL 2,mul_one]

end Star

end Barrier

end Chart
end DiskDet.Sobolev

