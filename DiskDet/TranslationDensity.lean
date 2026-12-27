import DiskDet.TranslationTail
import DiskDet.CorrectionLimit

/-! # From the concrete translation formula to the perimeter density

For each cutoff the coordinates are the retained real harmonic modes of
the actual coefficient and length pair. Expanding the shifted Gaussian
density identifies the entire Cameron–Martin factor including the three
marks. This gives the translated perimeter expectation and the sharp
supremum-norm bound on its logarithm.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace DiskDet.ModeChange.TranslationTail
open Gaussian SequenceLaw Translation

variable {K M : ℕ} {a : Charges} {ζ : ℂ} {s r : ℝ} {P : Measure State}

/-- Extend a finite vector by zero to translate the full state. -/
def extend (u : Vec K) (j : ℕ) : ℝ := if h : j < K then u ⟨j,h⟩ else 0

theorem first_extend (u : Vec K) : firstModes K (extend u) = u := by
  funext j
  simp [firstModes, extend, j.isLt]

theorem poly_finite (u : ℕ → ℝ) (M : ℕ) :
    poly M u = polynomial (firstModes (2*M) u) := by
  funext z
  unfold poly HarmonicEnergy.polynomial polynomial
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem poly_extend (u : Vec (2*M)) : poly M (extend u) = polynomial u := by
  rw [poly_finite, first_extend]

private theorem gauss_pos (a : Charges) (x : Vec K) :
    0 < ∏ i, gaussianPDFReal (center a.r a.β i) (Gaussian.variance a.r) (x i) := by
  apply Finset.prod_pos
  intro i _
  rw [gaussianPDFReal_precision a.hr]
  have := a.hr
  positivity

private theorem density_ratio (a : Charges) (x u : Vec K) :
    gaussianDensity a (x - u) / gaussianDensity a x =
      ENNReal.ofReal (likelihood a.r a.r (center a.r a.β) (center a.r a.β + u) x) := by
  unfold gaussianDensity
  rw [← ENNReal.ofReal_div_of_pos (gauss_pos a x)]
  congr 1
  rw [div_eq_iff (gauss_pos a x).ne', mul_comm, likelihood, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [pdf_mul_ratio a.hr a.hr, gaussianPDFReal_precision a.hr, gaussianPDFReal_precision a.hr,
    Pi.sub_apply, Pi.add_apply, show x i - u i - center a.r a.β i =
      x i - (center a.r a.β i + u i) by ring]

/-- The Cameron–Martin density for the shifted reference Gaussian is
precisely the exponential of the disk energy difference and mark term. -/
theorem cameron_martin (a : Charges) (hζ : IsPrimitiveRoot ζ 3)
    (hs : s = speed a.r a.β) (M : ℕ) (u x : ℕ → ℝ) :
    gaussianDensity a (firstModes (2*M) x - firstModes (2*M) u) /
      gaussianDensity a (firstModes (2*M) x) =
    ENNReal.ofReal (Real.exp (a.r^2 * (pairing (poly M x) (poly M u) -
      pairing (poly M u) (poly M u) / 2) - s * markSum ζ (poly M u))) := by
  have hm : markSum ζ (poly M u) = 2 * ∑ i, firstModes (2*M) u i * insertion i := by
    rw [mark_pairing hζ, poly_finite, markSum, marks]
    ring
  rw [density_ratio, likelihood_formula, div_self a.hr.ne', one_pow, one_mul, hm, hs]
  congr 2
  unfold pairing poly
  rw [HarmonicEnergy.polynomial_pairing, HarmonicEnergy.polynomial_pairing,
    ← Fin.sum_univ_eq_sum_range (fun j => x j * u j),
    ← Fin.sum_univ_eq_sum_range (fun j => u j * u j)]
  simp only [energy, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold firstModes center speed
  have := a.hr
  field_simp
  ring

/-- The new perimeter to the specified power for any finite translation. -/
def perimeterPower (s r : ℝ) (v : State × Vec K) : ℝ :=
  (∫ z : Boundary, Real.exp (s * evaluate v.2 z) ∂length v.1) ^ r

theorem measurable_perimeterPower (s r : ℝ) :
    Measurable (perimeterPower (K := K) s r) := by
  let κ : Kernel (State × Vec K) Boundary := length.comap Prod.fst measurable_fst
  let f := fun v : State × Vec K => fun z : Boundary => Real.exp (s * evaluate v.2 z)
  have h : StronglyMeasurable (Function.uncurry f) := by
    apply Measurable.stronglyMeasurable
    have hc (i : Fin K) : Measurable (basisValue i) :=
      (HarmonicMass.continuous_mode i.val).measurable
    unfold Function.uncurry f evaluate polynomial
    fun_prop
  exact (h.integral_kernel_prod_right (κ := κ)).measurable.pow_const r

theorem perimeterPower_nonneg (s r : ℝ) (v : State × Vec K) :
    0 ≤ perimeterPower s r v :=
  Real.rpow_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) r

theorem perimeterPower_neg (s r : ℝ) (w : State) (u : Vec (2*M)) :
    perimeterPower s r (w, -u) = perimeter length s (poly M (extend u)) w ^ r := by
  simp only [perimeterPower, perimeter, poly_extend, evaluate, polynomial, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, mul_neg]

variable (h : Formula P ζ a.r s r) (hζ : IsPrimitiveRoot ζ 3)
    (hs : s = speed a.r a.β)

/-- Lemma C.1 supplies every property of the finite-dimensional
translation data used in Lemma C.2. The empty cutoff is included. -/
def Formula.translation (h : Formula P ζ a.r s r) (hζ : IsPrimitiveRoot ζ 3)
    (hs : s = speed a.r a.β) (M : ℕ) : Translation P (2*M) where
  w := fun w => firstModes (2*M) w.1
  p := gaussianDensity a
  R := fun v => ENNReal.ofReal (perimeterPower s r v)
  T := fun u => translate s M (extend u)
  mw := (measurable_firstModes _).comp measurable_fst
  mp := (Finset.measurable_prod _ (fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i))).ennreal_ofReal
  mR := (measurable_perimeterPower _ _).ennreal_ofReal
  mT := fun u => measurable_translate _ _ _
  pos := fun v => (ENNReal.ofReal_pos.mpr (gauss_pos _ v)).ne'
  fin := fun _ => ENNReal.ofReal_ne_top
  mass := by
    haveI : IsProbabilityMeasure (modes a.r (center a.r a.β : Vec (2*M))) := by
      unfold modes
      infer_instance
    rw [← Measure.restrict_univ (μ := (volume : Measure (Vec (2*M)))),
      ← withDensity_apply _ MeasurableSet.univ, gaussianDensity_law, measure_univ]
  shift := by
    intro u w
    funext i
    simp [firstModes, translate, i.isLt, extend]
  translate := by
    intro u
    rw [h]
    congr 1
    funext w
    have hc := cameron_martin a hζ hs M (extend u) w.1
    rw [first_extend] at hc
    rw [hc, perimeterPower_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl

/-- The actual uniform norm of the boundary trigonometric polynomial. -/
def boundaryPolynomial (x : Vec K) : C(Boundary, ℝ) where
  toFun := evaluate x
  continuous_toFun := by
    have hc (i : Fin K) : Continuous (basisValue i) := HarmonicMass.continuous_mode i.val
    unfold evaluate polynomial
    fun_prop

def boundaryNorm (x : Vec K) := ‖boundaryPolynomial x‖

theorem boundaryNorm_neg (x : Vec K) : boundaryNorm (-x) = boundaryNorm x := by
  have he : boundaryPolynomial (-x) = -boundaryPolynomial x := by
    ext z
    change evaluate (-x) z = -evaluate x z
    simp [evaluate, polynomial]
  rw [boundaryNorm, he, norm_neg]
  rfl

theorem evaluate_abs_le (x : Vec K) (z : Boundary) : |evaluate x z| ≤ boundaryNorm x := by
  rw [← Real.norm_eq_abs]
  exact (boundaryPolynomial x).norm_coe_le_norm z

theorem Formula.controlled (M : ℕ) (hs0 : 0 ≤ s) :
    (h.translation hζ hs M).Controlled (fun u => |r| * (s * boundaryNorm u)) := by
  refine (h.translation hζ hs M).controlled_perimeter hs0 (fun w => length w)
    evaluate boundaryNorm (fun x => (boundaryPolynomial x).continuous.measurable)
    ?_ evaluate_abs_le (fun _ _ => rfl)
  intro x u z
  simp only [evaluate, polynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Formula.perimeterModel (M : ℕ) (hβ : 0 < a.β) (hr : a.r = boundaryCharge a.β)
    (hexp : r = 4 / a.β^2 - 2) :
    (h.translation hζ hs M).PerimeterModel a := by
  refine ⟨hβ, hr, rfl, fun w => ⟨length w, inferInstance⟩, ?_⟩
  intro w x
  change ENNReal.ofReal (perimeterPower s r (w,x)) = _
  unfold perimeterPower
  rw [hs, hexp]
  rfl

/-- The ordinary expectation from the displayed translation formula for Z. -/
def expectedPower (P : Measure State) (s r : ℝ) (v : Vec K) : ℝ :=
  ∫ w, (∫ z : Boundary, Real.exp (s * evaluate (v - firstModes K w.1) z) ∂length w) ^ r ∂P

private theorem measurable_integrand (s r : ℝ) (v : Vec K) :
    Measurable (fun w : State => perimeterPower s r (w, v - firstModes K w.1)) :=
  (measurable_perimeterPower s r).comp
    (measurable_id.prodMk (measurable_const.sub ((measurable_firstModes K).comp measurable_fst)))

theorem Formula.correction_eq (M : ℕ) :
    (h.translation hζ hs M).correction = expectedPower P s r := by
  funext v
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun w => perimeterPower_nonneg s r (w, v - firstModes (2*M) w.1)))
    (measurable_integrand s r v).aestronglyMeasurable).symm

variable [IsProbabilityMeasure P]
include h hζ hs

theorem Formula.integrable_power (M : ℕ) (hs0 : 0 ≤ s) (v : Vec (2*M)) :
    Integrable (fun w : State => perimeterPower s r (w, v - firstModes (2*M) w.1)) P := by
  refine ⟨(measurable_integrand s r v).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (perimeterPower_nonneg s r _)]
  exact (h.translation hζ hs M).Z_finite (h.controlled hζ hs M hs0) v

theorem Formula.prefix_law (M : ℕ) (hs0 : 0 ≤ s) :
    P.map (fun w => firstModes (2*M) w.1) =
      (modes a.r (center a.r a.β : Vec (2*M))).withDensity
        (fun v => ENNReal.ofReal (expectedPower P s r v)) := by
  let d := h.translation hζ hs M
  have he : (fun v : Vec (2*M) => ENNReal.ofReal (expectedPower P s r v)) = d.Z := by
    rw [← h.correction_eq hζ hs M]
    exact funext fun v => ENNReal.ofReal_toReal (d.Z_finite (h.controlled hζ hs M hs0) v).ne
  rw [he, ← gaussianDensity_law]
  exact d.density

/-- Lemma C.2 for every finite degree. The logarithmic change has the
paper's constant and the actual uniform norm on the circle. -/
theorem Formula.mode_density (M : ℕ) (hs0 : 0 ≤ s) :
    let Z := expectedPower (K := 2*M) P s r
    (∀ v, Integrable (fun w : State => perimeterPower s r
      (w, v - firstModes (2*M) w.1)) P) ∧
    Measurable Z ∧ (∀ v, 0 < Z v) ∧
    P.map (fun w => firstModes (2*M) w.1) =
      (modes a.r (center a.r a.β : Vec (2*M))).withDensity (fun v => ENNReal.ofReal (Z v)) ∧
    ∀ v u, |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * boundaryNorm u := by
  intro Z
  let d := h.translation hζ hs M
  have he : d.correction = Z := h.correction_eq hζ hs M
  have hc := h.controlled hζ hs M hs0
  refine ⟨h.integrable_power hζ hs M hs0, he ▸ d.measurable_correction,
    he ▸ d.correction_pos hc, h.prefix_law hζ hs M hs0, ?_⟩
  intro v u
  rw [← he, mul_assoc]
  exact d.log_bias hc (fun x => by rw [boundaryNorm_neg]) v u

end DiskDet.ModeChange.TranslationTail
