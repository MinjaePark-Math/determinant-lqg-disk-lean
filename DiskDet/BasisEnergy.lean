import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Basis-independent energy of the Sobolev inclusion

For the disk field, the squared norms of the images of an energy basis control
the second moments of the Gaussian series. The following real Hilbert-space
calculation reduces square summability in every basis to a calculation in a
single spectral basis. The disk-specific eigenvalue estimate enters separately.
-/

open scoped InnerProductSpace ENNReal
namespace DiskDet.BasisEnergy

variable {E F I J K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem hasSum_coeff_sq (b : HilbertBasis I ℝ E) (x : E) :
    HasSum (fun i => ⟪x, b i⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  convert b.hasSum_inner_mul_inner x x using 1
  · funext i
    rw [sq, real_inner_comm x (b i)]
  · exact (real_inner_self_eq_norm_sq x).symm

/-- The covariance sum in a pair of test directions is the inner product of
their adjoint images, independently of which Hilbert basis supplies the modes. -/
theorem covariance_hasSum (T : E →L[ℝ] F) (b : HilbertBasis I ℝ E) (x y : F) :
    HasSum (fun i => ⟪x, T (b i)⟫_ℝ * ⟪T (b i), y⟫_ℝ)
      ⟪T.adjoint x, T.adjoint y⟫_ℝ := by
  simpa only [T.adjoint_inner_left, T.adjoint_inner_right] using
    b.hasSum_inner_mul_inner (T.adjoint x) (T.adjoint y)

omit [CompleteSpace E] in
private theorem parseval_extended (b : HilbertBasis I ℝ E) (x : E) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪x, b i⟫_ℝ ^ 2) := by
  have h := hasSum_coeff_sq b x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable, h.tsum_eq]

private theorem energy_adjoint (T : E →L[ℝ] F) (b : HilbertBasis I ℝ E)
    (u : HilbertBasis K ℝ F) :
    ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ∑' k, ENNReal.ofReal (‖T.adjoint (u k)‖ ^ 2) := by
  calc
    _ = ∑' i, ∑' k, ENNReal.ofReal (⟪T (b i), u k⟫_ℝ ^ 2) :=
      tsum_congr fun i => parseval_extended u (T (b i))
    _ = ∑' k, ∑' i, ENNReal.ofReal (⟪T (b i), u k⟫_ℝ ^ 2) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [parseval_extended b (T.adjoint (u k))]
      apply tsum_congr
      intro i
      rw [T.adjoint_inner_left, real_inner_comm (T (b i)) (u k)]

/-- The squared Hilbert-Schmidt norm, allowing infinity, is independent of
the domain basis and its index set. -/
theorem energy_eq (T : E →L[ℝ] F) (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ E) :
    ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) = ∑' j, ENNReal.ofReal (‖T (c j)‖ ^ 2) := by
  obtain ⟨_, u, _⟩ := exists_hilbertBasis ℝ F
  exact (energy_adjoint T b u).trans (energy_adjoint T c u).symm

/-- A finite squared-norm sum certified in one Hilbert basis gives the same
finite sum in any other Hilbert basis, including the arbitrary smooth basis
used for the disk cutoff. -/
theorem hasSum_of_basis (T : E →L[ℝ] F) (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ E)
    (hs : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    HasSum (fun j => ‖T (c j)‖ ^ 2) (∑' i, ‖T (b i)‖ ^ 2) := by
  have h := energy_eq T b c
  have hfin := hs.tsum_ofReal_ne_top
  rw [h] at hfin
  have hc : Summable (fun j => ‖T (c j)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) hc] at h
  have heq := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at heq
  rw [heq]
  exact hc.hasSum

end DiskDet.BasisEnergy
