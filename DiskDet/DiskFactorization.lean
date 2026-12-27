import DiskDet.DiskAnomaly

/-! # Factorization of the disk determinant

The mixed Dirichlet integral of a compactly supported test and a harmonic
function vanishes. A test also leaves the boundary average and total
normal derivative unchanged. Thus the anomaly in Input A splits exactly. -/

open MeasureTheory Complex Metric InnerProductSpace
open scoped ContDiff ENNReal
namespace DiskDet.Sobolev

noncomputable section

private def pairingDensity (f g : ℂ → ℝ) (z : ℂ) :=
  fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z I * fderiv ℝ g z I

private theorem pairing_int {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IntegrableOn (pairingDensity f g) D := by
  have hf' := hf.continuous_fderiv (by simp)
  have hg' := hg.continuous_fderiv (by simp)
  have hc : Continuous (pairingDensity f g) := by
    unfold pairingDensity
    fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

theorem dirichlet_test_add (t : Test) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (ha : HarmonicOnNhd h D) :
    dirichlet (t.val + h) = dirichlet t.val + dirichlet h := by
  have he (z : ℂ) : pairingDensity (t.val + h) (t.val + h) z =
      pairingDensity t.val t.val z + pairingDensity h h z + 2 * pairingDensity h t.val z := by
    unfold pairingDensity
    rw [fderiv_add ((smooth t).differentiable (by simp) z) (hh.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply]
    ring
  have hzero : (∫ z in D, pairingDensity h t.val z) = 0 :=
    DirichletEnergy.disk_harmonic_test_energy ha ((smooth t).of_le (by simp)) (inside t)
  have ht := pairing_int (smooth t) (smooth t)
  have hi := pairing_int hh hh
  have hm := (pairing_int hh (smooth t)).const_mul 2
  have hsum : IntegrableOn (fun z => pairingDensity t.val t.val z + pairingDensity h h z) D :=
    ht.add hi
  change (2 * Real.pi)⁻¹ * (∫ z in D, pairingDensity (t.val + h) (t.val + h) z) =
    (2 * Real.pi)⁻¹ * (∫ z in D, pairingDensity t.val t.val z) +
    (2 * Real.pi)⁻¹ * (∫ z in D, pairingDensity h h z)
  simp_rw [he]
  rw [integral_add hsum hm, integral_add ht hi, integral_const_mul,
    hzero, mul_zero, add_zero, mul_add]

private theorem test_off_circle (t : Test) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) |(1:ℝ)|) :
    z ∉ tsupport t.val := by
  have he : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  exact fun h => (mem_ball_zero_iff.mp (inside t h)).ne he

theorem boundary_test_add (t : Test) (h : ℂ → ℝ) :
    boundaryMean (t.val + h) = boundaryMean h := by
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [Pi.add_apply, image_eq_zero_of_notMem_tsupport (test_off_circle t hz), zero_add]

theorem flux_test_add (t : Test) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) :
    fluxMean (t.val + h) = fluxMean h := by
  apply Real.circleAverage_congr_sphere
  intro z hz
  dsimp only
  rw [fderiv_add ((smooth t).differentiable (by simp) z) (hh.differentiable (by simp) z),
    fderiv_of_notMem_tsupport ℝ (test_off_circle t hz), zero_add]

private theorem harmonic_const (c : ℝ) : HarmonicOnNhd (fun _ : ℂ => c) D :=
  fun _ _ => ⟨contDiffAt_const, Filter.Eventually.of_forall (fun x => by
    simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply])⟩

theorem polynomial_harmonic (s : Finset ℕ) (a : ℕ → ℝ) :
    HarmonicOnNhd (HarmonicEnergy.polynomial s a) D := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [HarmonicEnergy.polynomial, Finset.sum_empty] using harmonic_const 0
  | @insert i s hi ih =>
    have he : HarmonicEnergy.polynomial (insert i s) a =
        a i • HarmonicMass.mode i + HarmonicEnergy.polynomial s a := by
      funext z
      simp only [HarmonicEnergy.polynomial, Finset.sum_insert hi, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact fun z hz => ((HarmonicMass.harmonic i D z hz).const_smul (c := a i)).add (ih z hz)

theorem boundaryCut_harmonic (k : ℕ) (y : ℕ → ℝ) (u : ℝ) :
    HarmonicOnNhd (boundaryCut k y u) D :=
  fun z hz => (polynomial_harmonic (Finset.range k) y z hz).add (harmonic_const u z hz)

variable {det : (ℂ → ℝ) → ℝ}

/-- The determinant of the sum splits off the determinant of the test. -/
theorem PolyakovAlvarez.add_test (hd : PolyakovAlvarez det) (t : Test)
    {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (ha : HarmonicOnNhd h D) (hf : fluxMean h = 0) :
    det (t.val + h) = det t.val * det h := by
  rw [hd.apply (t.val + h) ((smooth t).add hh) ((flux_test_add t hh).trans hf),
    hd.apply _ (smooth t) (flux_test t), hd.apply _ hh hf]
  unfold energyDet
  rw [dirichlet_test_add t hh ha, boundary_test_add, boundary_test, ← Real.exp_add]
  congr 1
  ring

/-- The full formula (cutoff-det), with arbitrary bulk and boundary
cutoffs and a free scalar. -/
theorem PolyakovAlvarez.cutoff_log (hd : PolyakovAlvarez det) (B : SmoothBasis)
    (n k : ℕ) (x y : ℕ → ℝ) (u : ℝ) :
    Real.log (det ((interiorCut B n x).val + boundaryCut k y u)) =
      -Gaussian.energy (SequenceLaw.firstModes n x) / 6 -
      Gaussian.energy (SequenceLaw.firstModes k y) / 6 - u / 3 := by
  rw [hd.add_test _ (boundaryCut_smooth k y u) (boundaryCut_harmonic k y u)
    (boundaryCut_flux k y u), hd.bulk, hd.harmonic, Gaussian.anomaly, TwoCharge.harmonicDet,
    ← Real.exp_add, Real.log_exp]
  ring

/-- Equation (factorization) with the determinant applied to the actual
smooth functions. -/
theorem PolyakovAlvarez.factorization (hd : PolyakovAlvarez det) (B : SmoothBasis)
    (n k : ℕ) (x y : ℕ → ℝ) (u : ℝ) :
    det ((interiorCut B n x).val + boundaryCut k y u) =
      det (interiorCut B n x).val * det (boundaryCut k y 0) * Real.exp (-u/3) := by
  rw [hd.add_test _ (boundaryCut_smooth k y u) (boundaryCut_harmonic k y u)
    (boundaryCut_flux k y u), hd.harmonic, hd.harmonic, TwoCharge.harmonicDet,
    TwoCharge.harmonicDet, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Equation (diag). When the two charges agree at each endpoint and
both frequency cutoffs equal `n`, the two determinant powers combine.
There are `n` bulk and `2n` real harmonic coordinates. -/
theorem PolyakovAlvarez.diagonal (hd : PolyakovAlvarez det) (B : SmoothBasis)
    (p q : ℝ) (n : ℕ) (W : H0) :
    let z := coordinates B W
    diskWeight B det p q p q n n W =
      ENNReal.ofReal ((q / p)^(3*n) *
        det ((interiorCut B n z.1.1).val + boundaryCut (2*n) z.1.2 z.2) ^
          (3 * (q^2-p^2))) := by
  intro z
  let t := interiorCut B n z.1.1
  let h := boundaryCut (2*n) z.1.2 z.2
  have hs := boundaryCut_smooth (2*n) z.1.2 z.2
  have hf := boundaryCut_flux (2*n) z.1.2 z.2
  have ht : 0 < det t.val := (hd _ (smooth t) (flux_test t)).1
  have hh : 0 < det h := (hd _ hs hf).1
  change ENNReal.ofReal ((q / p)^n * (q / p)^(2*n) * det t.val ^ (3*(q^2-p^2)) *
    det h ^ (3*(q^2-p^2))) = ENNReal.ofReal ((q / p)^(3*n) *
    det (t.val + h) ^ (3*(q^2-p^2)))
  rw [hd.add_test t hs (boundaryCut_harmonic _ _ _) hf, Real.mul_rpow ht.le hh.le,
    ← pow_add, show n+2*n = 3*n by omega, mul_assoc]

end
end DiskDet.Sobolev
