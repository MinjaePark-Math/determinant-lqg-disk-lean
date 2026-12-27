import DiskDet.BarrierScale

/-! # Exponential moments of three actual radial evaluations -/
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

theorem exp_three (n m k : ℕ) (z y w : Boundary) (a b c d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * X n x z + b * X m x y + c * X k x w + d)) ∂Pstd) =
    ENNReal.ofReal (Real.exp (a^2 * scale n + b^2 * scale m + c^2 * scale k +
      a*b*K (V n z) (V m y) + a*c*K (V n z) (V k w) + b*c*K (V m y) (V k w) + d)) := by
  let p : Fin 3 → D := ![V n z,V m y,V k w]
  let q : Fin 3 → ℝ := ![a,b,c]
  let L (x : ℕ → ℝ) := a * X n x z + b * X m x y + c * X k x w
  let t := a^2 * scale n + b^2 * scale m + c^2 * scale k +
    a*b*K (V n z) (V m y) + a*c*K (V n z) (V k w) + b*c*K (V m y) (V k w)
  have hz (i : Fin 3) (_ : i ∈ Finset.univ) : ‖(p i).val‖ < 1 :=
    mem_ball_zero_iff.mp (p i).property
  have hs (u v : D) : K u v = K v u := by
    rw [← Neumann.kernel_pairing,← Neumann.kernel_pairing,real_inner_comm]
  have he : (∑ i : Fin 3, ∑ j : Fin 3, q i * q j * K (p i) (p j)) = 2 * t := by
    simp [Fin.sum_univ_succ,p,q,diag]
    rw [hs (V m y) (V n z),hs (V k w) (V n z),hs (V k w) (V m y)]
    unfold t
    ring
  have h := linear_variance _ q (fun i => (p i).val) hz
  rw [he] at h
  have ht : 0 ≤ t := by linarith [hasSum_le (fun _ => sq_nonneg _) hasSum_zero h]
  have hL : (Pstd).map L = gaussianReal 0 (2 * t).toNNReal := by
    rw [← he,← field_linear_gaussian _ q (fun i => (p i).val) hz]
    apply Measure.map_congr
    filter_upwards [clean_ae] with x hx
    simp [L,X,fourier,V,hx,p,q,Fin.sum_univ_succ,add_assoc]
  have hW (x : ℕ → ℝ) :
      Real.exp (a * X n x z + b * X m x y + c * X k x w + d) =
        Real.exp (t+d) * weight 2 t (L x) := by
    unfold weight L
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mean_weight ht hL 2,mul_one]

end Barrier

end Chart
end DiskDet.Sobolev

