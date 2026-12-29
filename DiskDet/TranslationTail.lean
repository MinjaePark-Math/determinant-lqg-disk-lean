import DiskDet.HarmonicEnergy
import DiskDet.ConditionalTail
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.WithDensity

/-! # From the disk translation law to the conditional harmonic moments

Use the Dirichlet pairing of actual real harmonic polynomials and the
perimeter integral against a probability kernel on the unit circle.
All constants are uniform in the discarded frequency.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped Real ENNReal
noncomputable section
namespace DiskDet.ModeChange.TranslationTail
open HarmonicMass

abbrev Boundary := ↥(sphere (0 : ℂ) 1)

def poly (n : ℕ) (u : ℕ → ℝ) : ℂ → ℝ :=
  HarmonicEnergy.polynomial (Finset.range (2*n)) u

def pairing (f g : ℂ → ℝ) : ℝ :=
  (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1,
      fderiv ℝ f z 1 * fderiv ℝ g z 1 +
      fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I)

def single (j : ℕ) (t : ℝ) (k : ℕ) : ℝ := if k = j then t else 0

theorem poly_single {j n : ℕ} (hj : j < 2*n) (t : ℝ) :
    poly n (single j t) = fun z => t * mode j z := by
  funext z
  simp [poly, HarmonicEnergy.polynomial, single, hj]

theorem pairing_single {j n : ℕ} (hj : j < 2*n) (w : ℕ → ℝ) (t : ℝ) :
    pairing (poly n w) (poly n (single j t)) = w j * t := by
  rw [pairing, poly, poly, HarmonicEnergy.polynomial_pairing]
  simp [single, hj]

theorem coordinate {j n : ℕ} (hj : j < 2*n) (w : ℕ → ℝ) :
    pairing (poly n w) (mode j) = w j := by
  simpa only [poly_single hj, one_mul, mul_one] using pairing_single hj w 1

theorem mode_abs_le (j : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    |mode j z| ≤ Real.sqrt 2 := by
  rw [mode, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (div_le_self (by norm_num) (by simp))
  refine le_trans (mul_le_mul hs ?_ (abs_nonneg _) (Real.sqrt_nonneg _)) (mul_one _).le
  split
  · simpa [norm_pow, hz] using Complex.abs_re_le_norm (z ^ (j / 2 + 1))
  · simpa [norm_pow, hz] using Complex.abs_im_le_norm (z ^ (j / 2 + 1))

variable {q s r σ : ℝ} {j n : ℕ}

theorem displacement_bound (hj : j < 2*n) (hσ : |σ| = 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |poly n (single j (σ / q ^ 2)) z| ≤ Real.sqrt 2 / q ^ 2 := by
  rw [poly_single hj, abs_mul, abs_div, hσ, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (mode_abs_le j hz) (by positivity)).trans_eq (by ring)

def markSum (ζ : ℂ) (f : ℂ → ℝ) := f 1 + f ζ + f (ζ^2)

theorem mark_bound (hj : j < 2*n) (hσ : |σ| = 1)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    |markSum ζ (poly n (single j (σ / q ^ 2)))| ≤ 3 * Real.sqrt 2 / q ^ 2 := by
  unfold markSum
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (displacement_bound hj hσ (norm_one : ‖(1:ℂ)‖ = 1))
      (displacement_bound hj hσ hζ)))
    (displacement_bound hj hσ (show ‖ζ ^ 2‖ = 1 by rw [norm_pow, hζ, one_pow]))).trans_eq ?_)
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Kernel Ω Boundary} [IsMarkovKernel ν]

def perimeter (ν : Kernel Ω Boundary) (s : ℝ) (f : ℂ → ℝ) (ω : Ω) :=
  ∫ z : Boundary, Real.exp (-s * f z) ∂ν ω

omit [IsMarkovKernel ν] in
theorem measurable_perimeter {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable (perimeter ν s f) :=
  (show Continuous (fun z : Boundary => Real.exp (-s * f z)) by
    fun_prop).stronglyMeasurable.integral_kernel.measurable

theorem perimeter_bound (hj : j < 2*n) (hσ : |σ| = 1) (hs : 0 ≤ s) (ω : Ω) :
    let L := perimeter ν s (poly n (single j (σ / q^2))) ω
    0 < L ∧ |Real.log L| ≤ s * Real.sqrt 2 / q^2 := by
  let f := poly n (single j (σ / q^2))
  let A := s * Real.sqrt 2 / q^2
  have hf : Continuous f := by
    unfold f
    rw [poly_single hj]
    exact continuous_const.mul (continuous_mode j)
  have hi : Integrable (fun z : Boundary => Real.exp (-s * f z)) (ν ω) :=
    (show Continuous (fun z : Boundary => Real.exp (-s * f z)) by
      fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (z : Boundary) : -A ≤ -s * f z ∧ -s * f z ≤ A := by
    apply abs_le.mp
    rw [abs_mul, abs_neg, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (displacement_bound hj hσ
      (show ‖(z : ℂ)‖ = 1 by simp)) hs).trans_eq (by unfold A; ring)
  have hl : Real.exp (-A) ≤ perimeter ν s f ω := by
    simpa [perimeter] using integral_mono (integrable_const (Real.exp (-A))) hi
      (fun z => Real.exp_le_exp.mpr (hb z).1)
  have hu : perimeter ν s f ω ≤ Real.exp A := by
    simpa [perimeter] using integral_mono hi (integrable_const (Real.exp A))
      (fun z => Real.exp_le_exp.mpr (hb z).2)
  have hp := (Real.exp_pos _).trans_le hl
  exact ⟨hp, abs_le.mpr ⟨(Real.le_log_iff_exp_le hp).mpr hl, (Real.log_le_iff_le_exp hp).mpr hu⟩⟩

/-- The retained harmonic polynomial as a function on the plane. -/
def projection (a : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) := poly M (fun j => a j ω)

theorem measurable_projection {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j)) (M : ℕ) :
    Measurable (projection a M) := by
  apply measurable_pi_lambda
  intro z
  unfold projection poly HarmonicEnergy.polynomial
  fun_prop

/-- Input from Lemma C.1. The map must translate each coefficient through
degree n by the prescribed amount. Its law is specified by the displayed
density in the paper, evaluated with the actual planar energy pairing.
No bound on the density or the log perimeter is assumed. -/
structure Law (P : Measure Ω) (a : ℕ → Ω → ℝ) (ν : Kernel Ω Boundary)
    (ζ : ℂ) (q s r : ℝ) where
  T : ℕ → (ℕ → ℝ) → Ω → Ω
  mT : ∀ n u, Measurable (T n u)
  add : ∀ n u ω i, i < 2*n → a i (T n u ω) = a i ω + u i
  density : ∀ n u, P.map (T n u) = P.withDensity (fun ω => ENNReal.ofReal
    (Real.exp (q^2 * (pairing (projection a n ω) (poly n u) -
      pairing (poly n u) (poly n u) / 2) - s * markSum ζ (poly n u)) *
      perimeter ν s (poly n u) ω ^ r))

variable {a : ℕ → Ω → ℝ} {ζ : ℂ} {M : ℕ}

omit [IsMarkovKernel ν] in
theorem Law.preserve (d : Law P a ν ζ q s r) (hj : 2*M ≤ j) (t : ℝ) (ω : Ω) :
    projection a M (d.T (j/2+1) (single j t) ω) = projection a M ω := by
  funext z
  unfold projection poly HarmonicEnergy.polynomial
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm := Finset.mem_range.mp hk
  dsimp only
  rw [d.add (j/2+1) (single j t) ω k (by omega)]
  simp [single, show k ≠ j by omega]

theorem signed_energy (hq : 0 < q) (hj : j < 2*n) (hσ : |σ| = 1) (w : ℕ → ℝ) :
    let u := poly n (single j (σ / q^2))
    q^2 * (pairing (poly n w) u - pairing u u / 2) =
      σ * w j - 1 / (2 * q^2) := by
  have hσ' : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
  dsimp only
  rw [pairing_single hj, pairing_single hj]
  simp only [single, if_true]
  field_simp
  nlinarith

/-- Apply the translated law in one signed direction. -/
def Law.shift (d : Law P a ν ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (ha : ∀ k, Measurable (a k)) (hj : 2*M ≤ j) (hσ : |σ| = 1) :
    Shift P (projection a M) (fun ω => σ * a j ω) (momentCost q s r) := by
  let N := j/2 + 1
  let u := single j (σ / q^2)
  have hn : j < 2*N := by unfold N; omega
  have hu : Continuous (poly N u) := by
    unfold u
    rw [poly_single hn]
    exact continuous_const.mul (continuous_mode j)
  have hb := perimeter_bound (q := q) (ν := ν) hn hσ hs
  refine Shift.of_translation (m := markSum ζ (poly N u)) hs (d.T N u)
    (perimeter ν s (poly N u)) (d.mT N u) (by fun_prop) (measurable_perimeter hu)
    (fun ω => (hb ω).1) (d.preserve hj _) (mark_bound hn hσ hζ)
    (fun ω => (hb ω).2) ?_
  rw [d.density]
  congr 1
  funext ω
  unfold projection u
  rw [signed_energy hq hn hσ]

def Law.positive (d : Law P a ν ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (ha : ∀ k, Measurable (a k)) (hj : 2*M ≤ j) :
    Shift P (projection a M) (a j) (momentCost q s r) := by
  simpa only [one_mul] using d.shift hζ hq hs ha hj (abs_one : |(1 : ℝ)| = 1)

def Law.negative (d : Law P a ν ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (ha : ∀ k, Measurable (a k)) (hj : 2*M ≤ j) :
    Shift P (projection a M) (-(a j)) (momentCost q s r) := by
  simpa only [neg_one_mul] using d.shift hζ hq hs ha hj (by norm_num : |(-1 : ℝ)| = 1)

variable [IsFiniteMeasure P]

/-- Lemma C.3 with the normalized Dirichlet coefficient and the sigma
algebra generated by the retained harmonic polynomial. The indices
j = 2(n-1), 2(n-1)+1 give the two real modes of frequency n. -/
theorem Law.conditional_cosh (d : Law P a ν ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (ha : ∀ k, Measurable (a k)) (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let ξ := fun ω => pairing (projection a n ω) (mode j)
    Integrable (fun ω => Real.cosh (ξ ω)) P ∧
    ∀ᵐ ω ∂P, P[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection a M) inferInstance] ω ≤
      Real.exp ((1/2 + Real.sqrt 2 * s * (3 + |r|)) / q^2) := by
  intro ξ
  have he : ξ = a j := funext fun _ => coordinate (by omega) _
  have hj : 2*M ≤ j := by omega
  rw [he]
  exact (d.positive hζ hq hs ha hj).condExp_cosh (d.negative hζ hq hs ha hj)
    (measurable_projection ha M) (ha j)

/-- Lemma 4.9 for the planar series under the translation law. -/
theorem Law.conditional_tail (d : Law P a ν ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (ha : ∀ k, Measurable (a k)) (M : ℕ) :
    let H := fun ω => ∑' j, a j ω • planeMode j
    (∀ᵐ ω ∂P, HasSum (fun j => a j ω • planeMode j) (H ω)) ∧
    Integrable (fun ω => ‖H ω - ∑ j ∈ Finset.range (2*M), a j ω • planeMode j‖ ^ 2) P ∧
    ∀ᵐ ω ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), a j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection a M) inferInstance] ω ≤
        4 * π * Real.exp (momentCost q s r) / (M + 1) :=
  condExp_series_tail M ha (measurable_projection ha M)
    (fun k => d.positive hζ hq hs ha (Nat.le_add_left _ k))
    (fun k => d.negative hζ hq hs ha (Nat.le_add_left _ k))

/-! ## The concrete translation on the pair of coefficients and unit length -/

abbrev State := (ℕ → ℝ) × {μ : Measure Boundary // IsProbabilityMeasure μ}

def length : Kernel State Boundary :=
  ⟨fun w => w.2.val, measurable_subtype_coe.comp measurable_snd⟩

instance : IsMarkovKernel length := ⟨fun w => w.2.property⟩

theorem continuous_poly (n : ℕ) (u : ℕ → ℝ) : Continuous (poly n u) :=
  by
    unfold poly HarmonicEnergy.polynomial
    apply continuous_finset_sum
    exact fun k _ => continuous_const.mul (continuous_mode k)

def weighted (s : ℝ) (n : ℕ) (u : ℕ → ℝ) : Kernel State Boundary :=
  length.withDensity (fun _ z => ENNReal.ofReal (Real.exp (s * poly n u z)))

theorem weighted_apply (s : ℝ) (n : ℕ) (u : ℕ → ℝ) (w : State) :
    weighted s n u w =
      (length w).withDensity (fun z => ENNReal.ofReal (Real.exp (s * poly n u z))) := by
  apply Kernel.withDensity_apply
  have := continuous_poly n u
  unfold Function.uncurry
  fun_prop

theorem total_mass (s : ℝ) (n : ℕ) (u : ℕ → ℝ) (w : State) :
    weighted s n u w Set.univ ≠ 0 ∧ weighted s n u w Set.univ ≠ ⊤ := by
  have := continuous_poly n u
  have hc : Continuous (fun z : Boundary => Real.exp (s * poly n u z)) := by fun_prop
  have hi : Integrable (fun z : Boundary => Real.exp (s * poly n u z)) (length w) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [weighted_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ⟨fun he => ?_, hi.lintegral_lt_top.ne⟩
  obtain ⟨z,hz⟩ := ((lintegral_eq_zero_iff hc.measurable.ennreal_ofReal).mp he).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hz

def unitLength (s : ℝ) (n : ℕ) (u : ℕ → ℝ) (w : State) :
    {μ : Measure Boundary // IsProbabilityMeasure μ} :=
  ⟨(weighted s n u w Set.univ)⁻¹ • weighted s n u w, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (total_mass s n u w).1 (total_mass s n u w).2⟩⟩

/-- Add the finite polynomial and divide the tilted length measure by
its new total mass. Higher coefficients stay unchanged. -/
def translate (s : ℝ) (n : ℕ) (u : ℕ → ℝ) (w : State) : State :=
  (fun j => w.1 j + if j < 2*n then u j else 0, unitLength s n u w)

theorem measurable_translate (s : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    Measurable (translate s n u) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro j
    exact ((measurable_pi_apply j).comp measurable_fst).add measurable_const
  · apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((weighted s n u).measurable_coe MeasurableSet.univ).inv.mul
      ((weighted s n u).measurable_coe ht)

def coeff (j : ℕ) (w : State) := w.1 j

theorem measurable_coeff (j : ℕ) : Measurable (coeff j) :=
  (measurable_pi_apply j).comp measurable_fst

/-- The sole distributional input on the concrete space of pairs. -/
def Formula (P : Measure State) (ζ : ℂ) (q s r : ℝ) : Prop :=
  ∀ n u, P.map (translate s n u) = P.withDensity (fun w => ENNReal.ofReal
    (Real.exp (q^2 * (pairing (projection coeff n w) (poly n u) -
      pairing (poly n u) (poly n u) / 2) - s * markSum ζ (poly n u)) *
      perimeter length s (poly n u) w ^ r))

def Formula.law {P : Measure State} (h : Formula P ζ q s r) :
    Law P coeff length ζ q s r where
  T := translate s
  mT := measurable_translate s
  add := fun _ _ _ _ hi => by simp [translate, coeff, hi]
  density := h

/-- On the pair space, the actual C.1 identity implies C.3 directly. -/
theorem Formula.conditional_cosh {P : Measure State} [IsFiniteMeasure P]
    (h : Formula P ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q)
    (hs : 0 ≤ s) (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let ξ := fun w => pairing (projection coeff n w) (mode j)
    Integrable (fun w => Real.cosh (ξ w)) P ∧
    ∀ᵐ w ∂P, P[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * s * (3 + |r|)) / q^2) :=
  h.law.conditional_cosh hζ hq hs measurable_coeff hjn hMn

/-- C.1 also gives the conditional high-mode bound directly on the same
pair space, with no prior convergence assumption on the coefficients. -/
theorem Formula.conditional_tail {P : Measure State} [IsFiniteMeasure P]
    (h : Formula P ζ q s r) (hζ : ‖ζ‖ = 1) (hq : 0 < q) (hs : 0 ≤ s) (M : ℕ) :
    let H := fun w => ∑' j, coeff j w • planeMode j
    (∀ᵐ w ∂P, HasSum (fun j => coeff j w • planeMode j) (H w)) ∧
    Integrable (fun w => ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • planeMode j‖ ^ 2) P ∧
    ∀ᵐ w ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * π * Real.exp (momentCost q s r) / (M + 1) :=
  h.law.conditional_tail hζ hq hs measurable_coeff M

end DiskDet.ModeChange.TranslationTail
