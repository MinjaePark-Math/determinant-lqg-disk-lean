import DiskDet.SobolevDisk

open MeasureTheory Metric Complex Set
open scoped RealInnerProductSpace ComplexConjugate ContDiff
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

noncomputable section
namespace DiskDet.Sobolev.Neumann

/-! # Moment recursion for the Neumann energy space

A gradient orthogonal to the compact tests is weakly divergence free.
Its curl vanishes as well. The resulting complex identity for tests
zero on the circle forces all mixed moments to vanish as soon as the
holomorphic moments vanish. This avoids Fourier convergence at the boundary.
-/

def dz (f : ℂ → ℂ) (z : ℂ) :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

private def mon (a b : ℕ) (z : ℂ) := z ^ a * conj z ^ b

private theorem mon_smooth (a b : ℕ) : ContDiff ℝ ∞ (mon a b) :=
  (contDiff_id.pow a).mul (conjCLE.contDiff.pow b)

private theorem mon_deriv (a b : ℕ) (z : ℂ) :
    dz (mon a b) z = (a : ℂ) * mon (a - 1) b z := by
  have hh := (hasFDerivAt_pow (𝕜 := ℝ) (x := z) a).mul
    ((conjCLE.hasFDerivAt (x := z)).pow b)
  unfold dz
  change (fderiv ℝ ((fun x : ℂ => x ^ a) * (fun x => conjCLE x ^ b)) z 1 -
    I * fderiv ℝ ((fun x : ℂ => x ^ a) * (fun x => conjCLE x ^ b)) z I) / 2 = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one,
    conj_I, smul_eq_mul, nsmul_eq_mul, mon]
  linear_combination ((a : ℂ) * z^(a-1) * conj z ^ b -
    (b : ℂ) * z ^ a * conj z ^ (b-1)) * (-1/2) * I_sq

theorem disk_mem {f : ℂ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict D) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall

private def bubble (a b : ℕ) := mon a b - mon (a + 1) (b + 1)

private theorem bubble_smooth (a b : ℕ) : ContDiff ℝ ∞ (bubble a b) :=
  (mon_smooth a b).sub (mon_smooth _ _)

private theorem bubble_trace (a b : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : bubble a b z = 0 := by
  have ht : z * conj z = 1 := by rw [RCLike.mul_conj, hz]; norm_num
  change z ^ a * conj z ^ b - z ^ (a + 1) * conj z ^ (b + 1) = 0
  rw [pow_succ, pow_succ]
  linear_combination -(z ^ a * conj z ^ b) * ht

private theorem bubble_deriv (a b : ℕ) (z : ℂ) :
    dz (bubble a b) z = (a : ℂ) * mon (a-1) b z -
      ((a : ℂ) + 1) * mon a (b+1) z := by
  have h (i j) := (mon_smooth i j).differentiable (by simp) z
  have he : dz (bubble a b) z = dz (mon a b) z - dz (mon (a+1) (b+1)) z := by
    unfold dz bubble
    rw [fderiv_sub (h _ _) (h _ _)]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  rw [he, mon_deriv, mon_deriv, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

/-- Weak complex orthogonality to zero-trace tests, together with the
moments obtained from the harmonic modes, forces all mixed moments to vanish. -/
theorem mixed_moments (g : ℂ → ℂ) (hg : MemLp g 2 (volume.restrict D))
    (h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → (∀ z : ℂ, ‖z‖ = 1 → f z = 0) →
      (∫ z in D, g z * dz f z) = 0)
    (hp : ∀ n : ℕ, (∫ z in D, g z * z ^ n) = 0) (a b : ℕ) :
    (∫ z in D, g z * (z ^ a * conj z ^ b)) = 0 := by
  change (∫ z in D, g z * mon a b z) = 0
  have hint (c : ℂ) (i j : ℕ) :
      IntegrableOn (fun z => c * (g z * mon i j z)) D :=
    (hg.integrable_mul (disk_mem (mon_smooth i j).continuous)).const_mul c
  induction b generalizing a with
  | zero => simpa [mon] using hp a
  | succ b ih =>
    have he := h _ (bubble_smooth a b) (bubble_trace a b)
    have heq (z : ℂ) : g z * dz (bubble a b) z =
        (a : ℂ) * (g z * mon (a-1) b z) - ((a : ℂ) + 1) * (g z * mon a (b+1) z) := by
      rw [bubble_deriv]
      ring
    simp_rw [heq] at he
    rw [integral_sub (hint _ _ _) (hint _ _ _), integral_const_mul, integral_const_mul,
      ih (a-1), mul_zero, zero_sub, neg_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero a)

/-- For a real density the weak derivative condition alone annihilates
every nonconstant holomorphic moment. Use a test with no holomorphic
power and then conjugate the resulting identity. -/
theorem pure_moment_zero {g : ℂ → ℂ}
    (hr : ∀ᵐ z ∂volume.restrict D, conj (g z) = g z)
    (h : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → (∀ z : ℂ, ‖z‖ = 1 → f z = 0) →
      (∫ z in D, g z * dz f z) = 0) (n : ℕ) :
    (∫ z in D, g z * z ^ (n+1)) = 0 := by
  have he := h _ (bubble_smooth 0 n) (bubble_trace 0 n)
  simp only [bubble_deriv, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_sub, mon,
    pow_zero, mul_neg, integral_neg, neg_eq_zero] at he
  apply (starRingEnd ℂ).injective
  rw [map_zero, ← integral_conj]
  refine (integral_congr_ae ?_).trans he
  filter_upwards [hr] with z hz
  rw [map_mul, map_pow, hz]

end DiskDet.Sobolev.Neumann
