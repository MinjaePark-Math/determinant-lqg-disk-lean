import DiskDet.Boundary

/-! # Three marks and finite changes of both charges

In Dirichlet orthonormal coordinates the insertion has finite projection
`insertion`. We evaluate the actual harmonic polynomials at the three marks,
then compare the two tilted Gaussian measures. The disk input is the marginal
law of the projections relative to the shifted Gaussian, including its
perimeter density. Neither the likelihood ratio nor its mass is assumed.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace DiskDet.ModeChange
open DiskDet.Gaussian

variable {N K : ℕ}

/-- The order of the coordinates is cosine, sine, cosine, sine, ...
For the degree cutoff M use K = 2M. -/
def degree (i : Fin K) : ℕ := i.val / 2 + 1

def basisValue (i : Fin K) (z : ℂ) : ℝ :=
  Real.sqrt (2 / degree i) *
    (if i.val % 2 = 0 then (z ^ degree i).re else (z ^ degree i).im)

def polynomial (x : Fin K → ℝ) (z : ℂ) : ℝ := ∑ i, x i * basisValue i z

def marks (ζ : ℂ) (x : Fin K → ℝ) : ℝ :=
  polynomial x 1 + polynomial x ζ + polynomial x (ζ ^ 2)

/-- The coefficient of the normalized cosine of frequency n = 3k is
(3/2)√(2/n), giving the coefficient 1/k on the ordinary cosine. -/
def insertion (i : Fin K) : ℝ :=
  if i.val % 2 = 0 ∧ 3 ∣ degree i then 3 / 2 * Real.sqrt (2 / degree i) else 0

theorem insertion_polynomial (x : ℂ) :
    polynomial (insertion (K := K)) x =
      ∑ i : Fin K, if i.val % 2 = 0 ∧ 3 ∣ degree i then
        (3 / (degree i : ℝ)) * (x ^ degree i).re else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val % 2 = 0 ∧ 3 ∣ degree i
  · simp only [basisValue, insertion, if_pos h, if_pos h.left]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / degree i by positivity)
    linear_combination 3/2 * (x ^ degree i).re * hsq
  · simp [insertion, h]

theorem three_roots {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (n : ℕ) :
    (1 : ℂ) ^ n + ζ ^ n + (ζ ^ 2) ^ n = if 3 ∣ n then 3 else 0 := by
  rw [one_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  by_cases h : 3 ∣ n
  · rw [if_pos h, (hζ.pow_eq_one_iff_dvd n).mpr h]
    norm_num
  · rw [if_neg h]
    have hne := mt (hζ.pow_eq_one_iff_dvd n).mp h
    have hc : (ζ ^ n) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm n 3, pow_mul, hζ.pow_eq_one, one_pow]
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hc

theorem basis_marks {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (i : Fin K) :
    basisValue i 1 + basisValue i ζ + basisValue i (ζ ^ 2) = 2 * insertion i := by
  unfold basisValue insertion
  rw [← mul_add, ← mul_add]
  by_cases he : i.val % 2 = 0
  · rw [if_pos he, if_pos he, if_pos he, ← Complex.add_re, ← Complex.add_re, three_roots hζ]
    by_cases hd : 3 ∣ degree i <;> simp [hd, he]
    ring
  · rw [if_neg he, if_neg he, if_neg he, ← Complex.add_im, ← Complex.add_im, three_roots hζ]
    by_cases hd : 3 ∣ degree i <;> simp [hd, he]

/-- Equation (mark-pairing) for all finite harmonic expansions. -/
theorem mark_pairing {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (x : Fin K → ℝ) :
    (∑ i, x i * insertion i) = marks ζ x / 2 := by
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [marks, polynomial, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_add, basis_marks hζ]
  ring

def center (q β : ℝ) (i : Fin K) : ℝ := (β / q) * insertion i

def speed (q β : ℝ) := β * q / 2

/-- Expanding the Gaussian square accounts for the entire mark term.
The last summand is independent of the field. -/
theorem shifted_energy {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {q : ℝ} (hq : 0 < q)
    (β : ℝ) (x : Fin K → ℝ) :
    q ^ 2 * energy (x - center q β) =
      q ^ 2 * energy x - 2 * speed q β * marks ζ x +
        β ^ 2 * energy (insertion (K := K)) := by
  rw [← (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mp (mark_pairing hζ x)]
  simp only [energy, Pi.sub_apply, center, speed, ← mul_assoc, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- The finite Gaussian factor and the change in the zero-mode density
jointly give the three insertions from the mark-factor lemma. -/
theorem mark_factor {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {q : ℝ} (hq : 0 < q)
    (β c : ℝ) (x : Fin K → ℝ) :
    likelihood q q 0 (center q β) x * Real.exp ((3 * speed q β - q ^ 2) * c) =
      Real.exp (-(β ^ 2 * energy (insertion (K := K))) / 2) *
      Real.exp (speed q β * (marks ζ x + 3 * c)) * Real.exp (-(q ^ 2) * c) := by
  rw [likelihood_formula, div_self hq.ne', one_pow, one_mul, sub_zero,
    shifted_energy hζ hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Bulk and boundary precisions are independent. In the disk application
the boundary parameter satisfies r = 2/β + β/2. -/
structure Charges where
  q : ℝ
  r : ℝ
  β : ℝ
  hq : 0 < q
  hr : 0 < r

abbrev Block (N K : ℕ) := (Fin N → ℝ) × (Fin K → ℝ)

def reference (a : Charges) (N K : ℕ) : Measure (Block N K) :=
  (modes a.q 0).prod (modes a.r (center a.r a.β))

def law (a : Charges) (N : ℕ) (Z : (Fin K → ℝ) → ℝ) : Measure (Block N K) :=
  (reference a N K).withDensity (fun z => ENNReal.ofReal (Z z.2))

def gaussianWeight (ζ : ℂ) (a b : Charges) (z : Block N K) : ℝ :=
  anomaly z.1 ^ (3 * (b.q ^ 2 - a.q ^ 2)) * anomaly z.2 ^ (3 * (b.r ^ 2 - a.r ^ 2)) *
    Real.exp ((speed b.r b.β - speed a.r a.β) * marks ζ z.2)

/-- The weight F before normalization, including both marks and perimeter. -/
def weight (ζ : ℂ) (a b : Charges) (Z₀ Z₁ : (Fin K → ℝ) → ℝ) (z : Block N K) : ℝ :=
  gaussianWeight ζ a b z * (Z₁ z.2 / Z₀ z.2)

/-- Reciprocal of the partition function, including the squared shift. -/
def factor (a b : Charges) (N K : ℕ) : ℝ :=
  (b.q / a.q) ^ N * (b.r / a.r) ^ K *
    Real.exp (((a.β ^ 2 - b.β ^ 2) * energy (insertion (K := K))) / 2)

theorem factor_pos (a b : Charges) (N K : ℕ) : 0 < factor a b N K := by
  have := a.hq
  have := a.hr
  have := b.hq
  have := b.hr
  unfold factor
  positivity

theorem measurable_gaussianWeight (ζ : ℂ) (a b : Charges) :
    Measurable (gaussianWeight (N := N) (K := K) ζ a b) := by
  unfold gaussianWeight anomaly energy marks polynomial
  fun_prop

theorem measurable_weight (ζ : ℂ) (a b : Charges) {Z₀ Z₁ : (Fin K → ℝ) → ℝ}
    (h₀ : Measurable Z₀) (h₁ : Measurable Z₁) :
    Measurable (weight (N := N) ζ a b Z₀ Z₁) :=
  (measurable_gaussianWeight ζ a b).mul ((h₁.comp measurable_snd).div (h₀.comp measurable_snd))

theorem gaussianWeight_pos (ζ : ℂ) (a b : Charges) (z : Block N K) :
    0 < gaussianWeight ζ a b z := by
  unfold gaussianWeight anomaly
  positivity

theorem gaussian_ratio {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b : Charges)
    (z : Block N K) :
    likelihood a.q b.q 0 0 z.1 *
      likelihood a.r b.r (center a.r a.β) (center b.r b.β) z.2 =
      factor a b N K * gaussianWeight ζ a b z := by
  rw [scalar_likelihood, likelihood_formula, shifted_energy hζ a.hr, shifted_energy hζ b.hr]
  unfold factor gaussianWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((b.q / a.q) ^ N * (b.r / a.r) ^ K)]
  simp only [mul_assoc]
  congr 2
  unfold anomaly
  rw [← Real.exp_mul, ← Real.exp_mul]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem change_reference {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b : Charges) :
    (reference a N K).withDensity (fun z =>
      ENNReal.ofReal (factor a b N K * gaussianWeight ζ a b z)) = reference b N K := by
  unfold reference
  letI : IsProbabilityMeasure (modes a.q (0 : Fin N → ℝ)) := by unfold modes; infer_instance
  letI : IsProbabilityMeasure (modes a.r (center a.r a.β : Fin K → ℝ)) := by
    unfold modes; infer_instance
  rw [← weighted_modes a.hq b.hq 0 0,
    ← weighted_modes a.hr b.hr (center a.r a.β) (center b.r b.β), prod_withDensity]
  · congr 1
    funext z
    rw [← gaussian_ratio hζ, ENNReal.ofReal_mul]
    rw [scalar_likelihood, anomaly]
    have := a.hq
    have := b.hq
    positivity
  · unfold likelihood ratio
    fun_prop
  · unfold likelihood ratio
    fun_prop

/-- The relative density Z is evaluated at the source harmonic projection.
The factors from the Gaussian means and the perimeter are both needed. -/
theorem change_law {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b : Charges)
    {Z₀ Z₁ : (Fin K → ℝ) → ℝ} (h₀ : Measurable Z₀) (h₁ : Measurable Z₁)
    (hp : ∀ x, 0 < Z₀ x) :
    (law a N Z₀).withDensity (fun z =>
      ENNReal.ofReal (factor a b N K) * ENNReal.ofReal (weight ζ a b Z₀ Z₁ z)) =
      law b N Z₁ := by
  have hm := measurable_weight (N := N) ζ a b h₀ h₁
  have hg := measurable_gaussianWeight (N := N) (K := K) ζ a b
  unfold law
  rw [← change_reference hζ a b, ← withDensity_mul, ← withDensity_mul]
  · congr 1
    funext z
    have hc := factor_pos a b N K
    have hz := hp z.2
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hz.le,
      ← ENNReal.ofReal_mul (mul_pos hc (gaussianWeight_pos ζ a b z)).le]
    congr 1
    unfold weight
    field_simp
  all_goals fun_prop

section Project
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private theorem push_weight (P : Measure Ω) {X : Ω → Block N K} (hX : Measurable X)
    {w : Block N K → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (fun ω => w (X ω))).map X = (P.map X).withDensity w := by
  ext s hs
  rw [Measure.map_apply hX hs, withDensity_apply _ (hX hs), withDensity_apply _ hs,
    setLIntegral_map hs hw hX]

/-- Finite part of the mode-change proposition. X and Y extract the two
blocks on full source and target probability spaces. Supplying their laws
as Gaussian products corrected by Z suffices. Integrating F gives exactly
the inverse normalizing factor, even when the two cutoffs differ. -/
theorem mode_change {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b : Charges)
    {Z₀ Z₁ : (Fin K → ℝ) → ℝ} (h₀ : Measurable Z₀) (h₁ : Measurable Z₁)
    (hp : ∀ x, 0 < Z₀ x)
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω → Block N K} {Y : Ω' → Block N K}
    (hX : Measurable X) (hY : Measurable Y)
    (hs : P.map X = law a N Z₀) (ht : P'.map Y = law b N Z₁) :
    let F := fun ω => ENNReal.ofReal (weight ζ a b Z₀ Z₁ (X ω))
    (∫⁻ ω, F ω ∂P) = (ENNReal.ofReal (factor a b N K))⁻¹ ∧
    0 < (∫⁻ ω, F ω ∂P) ∧ (∫⁻ ω, F ω ∂P) < ⊤ ∧
    IsProbabilityMeasure (P.withDensity (Boundary.normalize P F)) ∧
    (P.withDensity (Boundary.normalize P F)).map X = P'.map Y := by
  intro F
  let c := ENNReal.ofReal (factor a b N K)
  let g := fun z : Block N K => ENNReal.ofReal (weight ζ a b Z₀ Z₁ z)
  have hg : Measurable g := (measurable_weight ζ a b h₀ h₁).ennreal_ofReal
  have hf : Measurable F := hg.comp hX
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (factor_pos a b N K)
  have he : (P.withDensity (fun ω => c * F ω)).map X = P'.map Y := by
    rw [push_weight P hX (w := fun z => c * g z) (measurable_const.mul hg), hs, ht]
    exact change_law hζ a b h₀ h₁ hp
  have mass := congrArg (fun μ : Measure (Block N K) => μ Set.univ) he
  simp only [Measure.map_apply hX MeasurableSet.univ, Measure.map_apply hY MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ, lintegral_const_mul _ hf] at mass
  have hm : (∫⁻ ω, F ω ∂P) = c⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans mass)
  have hpos : 0 < (∫⁻ ω, F ω ∂P) := hm.symm ▸ ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have hfin : (∫⁻ ω, F ω ∂P) < ⊤ := hm.symm ▸ ENNReal.inv_lt_top.mpr hc
  refine ⟨hm, hpos, hfin, Boundary.normalize_isProbability P hf hpos.ne' hfin.ne, ?_⟩
  have hn : Boundary.normalize P F = (fun ω => c * F ω) := by
    funext ω
    rw [Boundary.normalize, hm, div_eq_mul_inv, inv_inv, mul_comm]
  rw [hn, he]

end Project
end DiskDet.ModeChange
