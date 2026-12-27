import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Gaussian likelihoods for finite Dirichlet cutoffs

These statements use actual Borel Gaussian measures. The scale parameter `q` is
the positive square root of the precision. The anomaly relating the smooth
Laplacian determinant to Dirichlet energy is the analytic input from the paper.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace DiskDet.Gaussian

/-- A coordinate of the Weyl field at background charge `q` has variance `q⁻²`. -/
def variance (q : ℝ) : ℝ≥0 := ⟨(q ^ 2)⁻¹, inv_nonneg.mpr (sq_nonneg _)⟩

/-- Law of independent normal coordinates with a prescribed mean vector. -/
def modes {N : ℕ} (q : ℝ) (m : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun i => gaussianReal (m i) (variance q))

/-- The one-coordinate density ratio of two arbitrary Gaussian precisions and means. -/
def ratio (p q a b x : ℝ) : ℝ :=
  (q / p) * Real.exp ((p ^ 2 * (x - a) ^ 2 - q ^ 2 * (x - b) ^ 2) / 2)

theorem gaussianPDFReal_precision {q : ℝ} (hq : 0 < q) (m x : ℝ) :
    gaussianPDFReal m (variance q) x =
      q / Real.sqrt (2 * Real.pi) * Real.exp (-(q ^ 2 * (x - m) ^ 2) / 2) := by
  rw [gaussianPDFReal]
  change (Real.sqrt (2 * Real.pi * (q ^ 2)⁻¹))⁻¹ *
    Real.exp (-(x - m) ^ 2 / (2 * (q ^ 2)⁻¹)) = _
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_inv, Real.sqrt_sq hq.le]
  congr 1
  · simp [div_eq_mul_inv]
  · congr 1
    field_simp

theorem pdf_mul_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b x : ℝ) :
    gaussianPDFReal a (variance p) x * ratio p q a b x =
      gaussianPDFReal b (variance q) x := by
  rw [gaussianPDFReal_precision hp, gaussianPDFReal_precision hq, ratio]
  calc
    _ = (p / Real.sqrt (2 * Real.pi) * (q / p)) *
        (Real.exp (-(p ^ 2 * (x - a) ^ 2) / 2) *
        Real.exp ((p ^ 2 * (x - a) ^ 2 - q ^ 2 * (x - b) ^ 2) / 2)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      · field_simp
      · congr 1
        ring

theorem pi_pdf {N : ℕ} {q : ℝ} (hq : 0 < q) (m : Fin N → ℝ) :
    modes q m = (volume : Measure (Fin N → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (m i) (variance q) (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ (x : Fin N → ℝ), _ ∂((Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict _)) = _
  rw [Measure.restrict_pi_pi]
  have hI := Integrable.fintype_prod (f := fun i => gaussianPDFReal (m i) (variance q))
    (fun i => (integrable_gaussianPDFReal (m i) (variance q)).restrict (s := s i))
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)))]
  rw [integral_fintype_prod_eq_prod]
  have hv : variance q ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (q ^ 2)⁻¹ = 0 at h'
    exact (inv_ne_zero (pow_ne_zero 2 hq.ne')) h'
  simp_rw [gaussianReal_apply_eq_integral _ hv]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ _))

/-- Squared norm on the retained Dirichlet coordinates. -/
def energy {N : ℕ} (x : Fin N → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The cutoff relative determinant as a function of the anomaly energy. -/
def anomaly {N : ℕ} (x : Fin N → ℝ) : ℝ := Real.exp (-energy x / 6)

/-- The Gaussian likelihood for simultaneous changes of means and precisions. -/
def likelihood {N : ℕ} (p q : ℝ) (a b x : Fin N → ℝ) : ℝ :=
  ∏ i, ratio p q (a i) (b i) (x i)

theorem weighted_modes {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b : Fin N → ℝ) :
    (modes p a).withDensity (fun x => ENNReal.ofReal (likelihood p q a b x)) = modes q b := by
  classical
  rw [pi_pdf hp, pi_pdf hq, ← withDensity_mul]
  · congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))]
    congr 1
    rw [likelihood, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => pdf_mul_ratio hp hq _ _ _)
  · exact (Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDFReal _ _).comp
      (measurable_pi_apply i))).ennreal_ofReal
  · unfold likelihood ratio
    fun_prop

theorem likelihood_formula {N : ℕ} (p q : ℝ) (a b x : Fin N → ℝ) :
    likelihood p q a b x = (q / p) ^ N *
      Real.exp ((p ^ 2 * energy (x - a) - q ^ 2 * energy (x - b)) / 2) := by
  classical
  simp only [likelihood, ratio, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [energy, Pi.sub_apply, Finset.mul_sum]

/-- The normalized matter power in the paper for arbitrary positive background charges. -/
theorem scalar_likelihood {N : ℕ} (p q : ℝ)
    (x : Fin N → ℝ) :
    likelihood p q 0 0 x = (q / p) ^ N * anomaly x ^ (3 * (q ^ 2 - p ^ 2)) := by
  rw [likelihood_formula, sub_zero, anomaly, ← Real.exp_mul]
  congr 2
  ring

/-- The determinant weights compose pointwise before passing to any limit. -/
theorem likelihood_cocycle {N : ℕ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b c x : Fin N → ℝ) :
    likelihood p q a b x * likelihood q r b c x = likelihood p r a c x := by
  rw [likelihood_formula, likelihood_formula, likelihood_formula]
  rw [mul_mul_mul_comm, ← mul_pow, ← Real.exp_add]
  congr 1
  · congr 1
    field_simp
  · congr 1
    ring

/-- For the coupled loop prescription, condition on auxiliary field coordinates;
the mean vectors contain these coordinates multiplied by their respective couplings. -/
theorem conditional_shift {N : ℕ} (a b : Fin N → ℝ) :
    (modes 2 a).withDensity (fun x =>
      ENNReal.ofReal ((anomaly (x - b) / anomaly (x - a)) ^ (12 : ℕ))) = modes 2 b := by
  convert weighted_modes (p := 2) (q := 2) (by norm_num) (by norm_num) a b using 2
  funext x
  congr 1
  rw [likelihood_formula, anomaly, anomaly, ← Real.exp_sub, ← Real.exp_nat_mul]
  norm_num
  ring

/-- The independent boundary data are retained by the scalar cutoff weight. -/
theorem boundary_times_weighted_modes {B : Type*} [MeasurableSpace B]
    (boundary : Measure B) [SFinite boundary] {N : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (a b : Fin N → ℝ) :
    (boundary.prod (modes p a)).withDensity
      (fun z => ENNReal.ofReal (likelihood p q a b z.2)) = boundary.prod (modes q b) := by
  letI : IsProbabilityMeasure (modes p a) := by unfold modes; infer_instance
  rw [← weighted_modes hp hq a b, prod_withDensity_right]
  unfold likelihood ratio
  fun_prop

/-- Integrating the vector likelihood under the source gives exactly one. -/
theorem likelihood_mass {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b : Fin N → ℝ) :
    ∫⁻ x, ENNReal.ofReal (likelihood p q a b x) ∂modes p a = 1 := by
  have h := congrArg (fun μ : Measure (Fin N → ℝ) => μ Set.univ) (weighted_modes hp hq a b)
  simpa [withDensity_apply, modes] using h

/-- The finite-cutoff partition function before normalization. -/
theorem scalar_partition {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (anomaly x ^ (3 * (q ^ 2 - p ^ 2))) ∂modes p 0 =
      ENNReal.ofReal ((p / q) ^ N) := by
  have hinv : (p / q) ^ N * (q / p) ^ N = 1 := by
    rw [← mul_pow]
    have : p / q * (q / p) = 1 := by field_simp
    simp [this]
  have hfactor (x : Fin N → ℝ) :
      ENNReal.ofReal (anomaly x ^ (3 * (q ^ 2 - p ^ 2))) =
        ENNReal.ofReal ((p / q) ^ N) * ENNReal.ofReal (likelihood p q 0 0 x) := by
    rw [← ENNReal.ofReal_mul (by positivity), scalar_likelihood, ← mul_assoc, hinv, one_mul]
  simp_rw [hfactor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, likelihood_mass hp hq, mul_one]

/-- The actual finite Gaussian law after raising the anomaly to the paper's matter power. -/
theorem finite_matter_weight {N : ℕ} {c₀ c₁ : ℝ} (h₀ : c₀ < 25) (h₁ : c₁ < 25) :
    let p := Real.sqrt ((25 - c₀) / 6)
    let q := Real.sqrt ((25 - c₁) / 6)
    (modes p (0 : Fin N → ℝ)).withDensity (fun x =>
      ENNReal.ofReal ((q / p) ^ N * anomaly x ^ ((c₀ - c₁) / 2))) =
      modes q 0 := by
  dsimp only
  have hp : 0 < Real.sqrt ((25 - c₀) / 6) := Real.sqrt_pos.2 (by linarith)
  have hq : 0 < Real.sqrt ((25 - c₁) / 6) := Real.sqrt_pos.2 (by linarith)
  have hpow : (c₀ - c₁) / 2 =
      3 * (Real.sqrt ((25 - c₁) / 6) ^ 2 - Real.sqrt ((25 - c₀) / 6) ^ 2) := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring
  simp_rw [hpow, ← scalar_likelihood]
  exact weighted_modes hp hq 0 0

/-- Scaling all retained centered Gaussian coordinates implements the tilted law. -/
theorem rescale_modes {N : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (modes p (0 : Fin N → ℝ)).map (fun x i => (p / q) * x i) = modes q 0 := by
  unfold modes
  rw [Measure.pi_map_pi (f := fun _ : Fin N => fun x : ℝ => p / q * x)
    (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  simp only [Pi.zero_apply, mul_zero]
  congr 1
  apply NNReal.eq
  change (p / q) ^ 2 * (p ^ 2)⁻¹ = (q ^ 2)⁻¹
  field_simp

/-- Loss of integrability at the charge-25 threshold already occurs in one mode.
The source mass is a genuine Gaussian on the line, including its normalization. -/
theorem one_mode_divergence {p d : ℝ} (hp : 0 < p) (hd : p ^ 2 / 2 ≤ d) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (d * x ^ 2)) ∂gaussianReal 0 (variance p) = ⊤ := by
  have hv : variance p ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    change (p ^ 2)⁻¹ = 0 at h'
    exact (inv_ne_zero (pow_ne_zero 2 hp.ne')) h'
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have hbase : 0 < p / Real.sqrt (2 * Real.pi) := by positivity
  apply top_unique
  calc
    ⊤ = ∫⁻ _ : ℝ, ENNReal.ofReal (p / Real.sqrt (2 * Real.pi)) := by
      rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbase).ne']
    _ ≤ _ := lintegral_mono fun x => by
      rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal_precision hp, sub_zero, mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_right hbase.le
      rw [Real.one_le_exp_iff]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg x)]

end DiskDet.Gaussian
