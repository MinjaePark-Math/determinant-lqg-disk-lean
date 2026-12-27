import DiskDet.HarmonicMass
import DiskDet.HarmonicMoments
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # Energy normalization of the harmonic monomials
The cosine and sine modes have zero circle average and form an orthonormal
family for the Dirichlet pairing divided by `2π`. -/

open MeasureTheory Metric Complex Set
open scoped Real ComplexConjugate ContDiff

namespace DiskDet.HarmonicEnergy
open HarmonicMass

noncomputable section

/-- The boundary normalization holds on every centered circle. -/
theorem circle_average (j : ℕ) (R : ℝ) : Real.circleAverage (mode j) 0 R = 0 := by
  rw [HarmonicOnNhd.circleAverage_eq (harmonic j (closedBall 0 |R|))]
  simp [mode]

private def proj (j : ℕ) : ℂ →L[ℝ] ℝ :=
  if j % 2 = 0 then reCLM else imCLM

private def scale (j : ℕ) :=
  Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) * ((j / 2 + 1 : ℕ) : ℝ)

private theorem direction (j : ℕ) (z v : ℂ) :
    fderiv ℝ (mode j) z v = scale j * proj j (z^(j/2) * v) := by
  let n := j/2 + 1
  have hp := hasFDerivAt_pow (𝕜 := ℝ) (x := z) n
  have hd := ((proj j).hasFDerivAt.comp z hp).const_smul (Real.sqrt (2 / (n : ℝ)))
  have he : mode j = Real.sqrt (2 / (n : ℝ)) • ((proj j) ∘ (fun z : ℂ => z^n)) := by
    ext x
    by_cases hj : j % 2 = 0 <;> simp [mode, n, proj, hj]
  rw [he, hd.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
    smul_mul_assoc, map_nsmul, nsmul_eq_mul]
  unfold scale n
  rw [Nat.add_sub_cancel, mul_assoc]

/-- Euler's identity for the homogeneous polynomial of degree `j / 2 + 1`. -/
theorem radial_derivative (j : ℕ) (z : ℂ) :
    fderiv ℝ (mode j) z z = ((j / 2 + 1 : ℕ) : ℝ) * mode j z := by
  rw [direction, ← pow_succ]
  by_cases hj : j % 2 = 0 <;> simp [mode, proj, scale, hj] <;> ring

theorem radial_average (j : ℕ) (R : ℝ) :
    Real.circleAverage (fun z => fderiv ℝ (mode j) z z) 0 R = 0 := by
  simp_rw [radial_derivative]
  change Real.circleAverage (((j / 2 + 1 : ℕ) : ℝ) • mode j) 0 R = 0
  rw [Real.circleAverage_smul, circle_average, smul_zero]

private def phase (j : ℕ) : ℂ := if j % 2 = 0 then 1 else -I

private def pairing (i j : ℕ) (z : ℂ) :=
  fderiv ℝ (mode i) z 1 * fderiv ℝ (mode j) z 1 +
  fderiv ℝ (mode i) z I * fderiv ℝ (mode j) z I

private theorem pairing_eq (i j : ℕ) (z : ℂ) :
    pairing i j z = scale i * scale j *
      ((phase i * conj (phase j)) * (z^(i/2) * conj (z^(j/2)))).re := by
  unfold pairing
  simp only [direction, mul_one]
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp [proj, phase, hi, hj, Complex.mul_re, Complex.mul_im, -map_pow] <;> ring

private theorem disk_moment (n : ℕ) :
    (∫ z in ball (0 : ℂ) 1, ‖z^n‖^2) = π / ((n : ℝ)+1) := by
  let f : ℝ → ℝ := (Iio 1).indicator (fun r => r ^ (2*n + 1))
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, f p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) 1 ↔ p.1 < 1 := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hpos]
      by_cases h : p.1 < 1
      · simp only [f, Set.indicator_of_mem (hmem.mpr h),
          Set.indicator_of_mem (show p.1 ∈ Iio 1 from h), norm_pow,
          Complex.norm_polarCoord_symm, abs_of_pos hpos, smul_eq_mul, mul_one]
        rw [pow_succ _ (2*n), mul_comm 2 n, pow_mul, mul_comm]
      · simp only [f, Set.indicator_of_notMem (mt hmem.mp h),
          Set.indicator_of_notMem (show p.1 ∉ Iio 1 from h), smul_zero, zero_mul]
    _ = _ := by
      rw [Measure.volume_eq_prod, setIntegral_prod_mul f (fun _ : ℝ => (1 : ℝ))]
      unfold f
      rw [setIntegral_indicator measurableSet_Iio,
        Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
        integral_pow, intervalIntegral.integral_const]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]
      field_simp
      ring

private theorem orthogonal_power {n m : ℕ} (hne : n ≠ m) :
    (∫ z in ball (0 : ℂ) 1, z^n * conj (z^m)) = 0 := by
  have hr : HarmonicMoments.Radial (fun _ => 1) := ⟨continuous_const, fun _ _ => rfl⟩
  simpa using HarmonicMoments.orthogonal_complex hr hne

private theorem diagonal_power (n : ℕ) :
    (∫ z in ball (0 : ℂ) 1, z^n * conj (z^n)) = (π / ((n : ℝ) + 1) : ℝ) := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal, disk_moment]

private theorem phase_eq (i j : ℕ) (h : i / 2 = j / 2) :
    (phase i * conj (phase j)).re = if i = j then 1 else 0 := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    first
    | have he : i = j := by omega
      simp [phase, he, hj]
    | have he : i ≠ j := by omega
      simp [phase, hi, hj, he]

private theorem pairing_integral (i j : ℕ) :
    (∫ z in ball (0 : ℂ) 1, pairing i j z) =
      2*π * (if i = j then 1 else 0) := by
  have hint : IntegrableOn (fun z : ℂ => (phase i * conj (phase j)) *
      (z^(i/2) * conj (z^(j/2)))) (ball 0 1) :=
    ((show Continuous (fun z : ℂ => (phase i * conj (phase j)) *
      (z^(i/2) * conj (z^(j/2)))) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hR := integral_re hint
  simp only [RCLike.re_to_complex] at hR
  simp_rw [pairing_eq]
  rw [integral_const_mul, hR, integral_const_mul]
  by_cases h : i / 2 = j / 2
  · rw [h, diagonal_power, Complex.mul_re, phase_eq i j h, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.ofReal_re]
    split_ifs with he
    · subst j
      rw [← sq, scale, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
      field_simp
    · ring
  · have hne : i ≠ j := by omega
    rw [orthogonal_power h, mul_zero, Complex.zero_re, mul_zero, if_neg hne, mul_zero]

/-- Dirichlet orthonormality of the ordered sine and cosine modes. -/
theorem mode_energy (i j : ℕ) :
    (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1,
      fderiv ℝ (mode i) z 1 * fderiv ℝ (mode j) z 1 +
      fderiv ℝ (mode i) z I * fderiv ℝ (mode j) z I) = if i = j then 1 else 0 := by
  change (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1, pairing i j z) = _
  rw [pairing_integral, inv_mul_cancel_left₀ (by positivity)]

/-- A finite linear combination with arbitrary real coefficients. -/
def polynomial (s : Finset ℕ) (a : ℕ → ℝ) (z : ℂ) : ℝ := ∑ j ∈ s, a j * mode j z

theorem polynomial_average (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) :
    Real.circleAverage (polynomial s a) 0 R = 0 := by
  have he : polynomial s a = ∑ j ∈ s, a j • mode j := by
    funext z
    simp [polynomial, Finset.sum_apply]
  rw [he, Real.circleAverage_sum]
  · simp [Real.circleAverage_smul, circle_average]
  · exact fun i _ => ((continuous_mode i).continuousOn.circleIntegrable').const_smul

theorem polynomial_direction (s : Finset ℕ) (a : ℕ → ℝ) (z v : ℂ) :
    fderiv ℝ (polynomial s a) z v = ∑ i ∈ s, a i * fderiv ℝ (mode i) z v := by
  have hd (i) : DifferentiableAt ℝ (mode i) z :=
    (HarmonicMoments.harmonic_smooth i).differentiable (by simp) z
  unfold polynomial
  rw [fderiv_fun_sum (A := fun i x => a i * mode i x)
    (fun i _ => (hd i).const_mul _), ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (hd i)]; rfl

theorem polynomial_radial_average (s : Finset ℕ) (a : ℕ → ℝ) (R : ℝ) :
    Real.circleAverage (fun z => fderiv ℝ (polynomial s a) z z) 0 R = 0 := by
  have he : (fun z => fderiv ℝ (polynomial s a) z z) =
      polynomial s (fun i => a i * ((i / 2 + 1 : ℕ) : ℝ)) := by
    funext z
    rw [polynomial_direction]
    simp only [polynomial, radial_derivative, mul_assoc]
  rw [he, polynomial_average]

private theorem pairing_integrable (i j : ℕ) :
    IntegrableOn (pairing i j) (ball 0 1) := by
  have hc : Continuous (pairing i j) := by
    rw [funext (pairing_eq i j)]
    fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

/-- The energy pairing of finite combinations is their Euclidean dot product. -/
theorem polynomial_pairing (s : Finset ℕ) (a b : ℕ → ℝ) :
    (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1,
      fderiv ℝ (polynomial s a) z 1 * fderiv ℝ (polynomial s b) z 1 +
      fderiv ℝ (polynomial s a) z I * fderiv ℝ (polynomial s b) z I) =
    ∑ j ∈ s, a j * b j := by
  let P := fun i j z => (a i * b j) * pairing i j z
  have hi (i j) : Integrable (P i j) (volume.restrict (ball 0 1)) :=
    (pairing_integrable i j).const_mul _
  have he (z : ℂ) :
      fderiv ℝ (polynomial s a) z 1 * fderiv ℝ (polynomial s b) z 1 +
      fderiv ℝ (polynomial s a) z I * fderiv ℝ (polynomial s b) z I =
      ∑ i ∈ s, ∑ j ∈ s, P i j z := by
    simp only [polynomial_direction, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold P pairing
      ring
  simp_rw [he]
  rw [integral_finset_sum s (fun i _ => integrable_finset_sum s (fun j _ => hi i j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finset_sum s (fun j _ => hi i j), Finset.mul_sum, Finset.sum_eq_single_of_mem i hi']
  · unfold P
    rw [integral_const_mul, pairing_integral, if_pos rfl, mul_one]
    field_simp
  · intro j _ hji
    unfold P
    rw [integral_const_mul, pairing_integral, if_neg hji.symm]
    ring

/-- The normalized Dirichlet integral of a harmonic polynomial. -/
theorem polynomial_energy (s : Finset ℕ) (a : ℕ → ℝ) :
    (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1,
      (fderiv ℝ (polynomial s a) z 1)^2 + (fderiv ℝ (polynomial s a) z I)^2) =
    ∑ j ∈ s, (a j)^2 := by
  simpa only [sq] using polynomial_pairing s a a

end
end DiskDet.HarmonicEnergy
