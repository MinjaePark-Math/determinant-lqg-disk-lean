import DiskDet.ModeChange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Harmonic tail estimates from two translations

Integrating against arbitrary low-mode weights gives a conditional estimate
without selecting a version of a conditional law. Taking the weight to be a
normalized finite likelihood gives the uniform tail estimate after tilting.
-/
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace DiskDet.ModeChange

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} {low : Ω → A} {ξ : Ω → ℝ} {b : ℝ}

/-- A translation preserving the first M modes. The log-density bound is the
one-sided estimate from the translation formula, with b = (1/2+C)/r² for
boundary charge r. -/
structure Shift (P : Measure Ω) (low : Ω → A) (ξ : Ω → ℝ) (b : ℝ) where
  T : Ω → Ω
  D : Ω → ℝ≥0∞
  mT : Measurable T
  mD : Measurable D
  preserve : ∀ ω, low (T ω) = low ω
  translate : P.map T = P.withDensity D
  lower : ∀ ω, ENNReal.ofReal (Real.exp (ξ ω - b)) ≤ D ω

theorem Shift.exp_moment (d : Shift P low ξ b) (hm : Measurable low)
    {F : A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (ξ ω)) * F (low ω) ∂P) ≤
      ENNReal.ofReal (Real.exp b) * ∫⁻ ω, F (low ω) ∂P := by
  have hi : (∫⁻ ω, d.D ω * F (low ω) ∂P) = ∫⁻ ω, F (low ω) ∂P := by
    change (∫⁻ ω, (d.D * (F ∘ low)) ω ∂P) = _
    rw [← lintegral_withDensity_eq_lintegral_mul _ d.mD (hF.comp hm),
      ← d.translate, lintegral_map (hF.comp hm) d.mT]
    simp only [Function.comp_apply, d.preserve]
  rw [← hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  calc
    _ = ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (ξ ω - b)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.lower ω) (zero_le _)

theorem Shift.cosh_moment (d : Shift P low ξ b) (e : Shift P low (-ξ) b)
    (hm : Measurable low) (hx : Measurable ξ) {F : A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (Real.cosh (ξ ω)) * F (low ω) ∂P) ≤
      ENNReal.ofReal (Real.exp b) * ∫⁻ ω, F (low ω) ∂P := by
  have fac (x : ℝ) : ENNReal.ofReal (Real.cosh x) =
      ENNReal.ofReal (1/2) * (ENNReal.ofReal (Real.exp x) + ENNReal.ofReal (Real.exp (-x))) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2), Real.cosh_eq]
    congr 1
    ring
  simp_rw [fac, mul_assoc, add_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (d.exp_moment hm hF) (e.exp_moment hm hF)) (zero_le _)).trans ?_
  have hhalf : ENNReal.ofReal (1/2) * 2 = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
  rw [← two_mul, ← mul_assoc, hhalf, one_mul]

theorem square_le_two_cosh (x : ℝ) : x ^ 2 ≤ 2 * Real.cosh x := by
  have h : 0 ≤ |x| / 2 := by positivity
  have hs := pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
  have ht := Real.cosh_two_mul (|x| / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_abs, Real.cosh_sq] at ht
  rw [div_pow, sq_abs] at hs
  linarith

theorem Shift.square_moment (d : Shift P low ξ b) (e : Shift P low (-ξ) b)
    (hm : Measurable low) (hx : Measurable ξ) {F : A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (ξ ω ^ 2) * F (low ω) ∂P) ≤
      2 * ENNReal.ofReal (Real.exp b) * ∫⁻ ω, F (low ω) ∂P := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * Real.cosh (ξ ω)) * F (low ω) ∂P :=
      lintegral_mono fun ω => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (square_le_two_cosh _)) (zero_le _)
    _ ≤ _ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_ofNat]
      exact mul_le_mul_of_nonneg_left (d.cosh_moment e hm hx hF) (zero_le _)

/-- The coefficient norm squared π/[n(n+1)] at n = M+j+1. -/
def massCoeff (M j : ℕ) : ℝ :=
  Real.pi / (((M : ℝ) + j + 1) * (M + j + 2))

theorem massCoeff_sum (M : ℕ) :
    (∑' j, ENNReal.ofReal (massCoeff M j)) ≤ ENNReal.ofReal (Real.pi / (M + 1)) := by
  have hs (k : ℕ) : (∑ j ∈ Finset.range k, massCoeff M j) =
      Real.pi / (M + 1) - Real.pi / ((M : ℝ) + k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, massCoeff, Nat.cast_succ]
      rw [show (M : ℝ) + (k + 1) + 1 = M + k + 2 by ring]
      field_simp
      ring
  apply ENNReal.tsum_le_of_sum_range_le
  intro k
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; unfold massCoeff; positivity), hs]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))

/-- Coefficients indexed from degree M+1, separately for each parity. -/
def halfTail (M : ℕ) (x : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (massCoeff M j) * ENNReal.ofReal (x j ω ^ 2)

theorem measurable_halfTail (M : ℕ) {x : ℕ → Ω → ℝ} (hx : ∀ j, Measurable (x j)) :
    Measurable (halfTail M x) := by
  unfold halfTail
  exact Measurable.ennreal_tsum (by intro j; fun_prop)

theorem halfTail_bound (M : ℕ) {x : ℕ → Ω → ℝ} (hx : ∀ j, Measurable (x j))
    (d : ∀ j, Shift P low (x j) b) (e : ∀ j, Shift P low (-(x j)) b)
    (hm : Measurable low) {F : A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, halfTail M x ω * F (low ω) ∂P) ≤
      ENNReal.ofReal (Real.pi / (M + 1)) * (2 * ENNReal.ofReal (Real.exp b) *
        ∫⁻ ω, F (low ω) ∂P) := by
  simp only [halfTail, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [lintegral_tsum (by intro j; exact Measurable.aemeasurable (by fun_prop))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (massCoeff_sum M) (zero_le _))
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc 2]
  exact mul_le_mul_of_nonneg_left ((d j).square_moment (e j) hm (hx j) hF) (zero_le _)

/-- Uniform squared-tail estimate, including arbitrary nonnegative weights
depending on the preserved data. For the harmonic L² estimate use the two
Parseval coefficient series for the cosine and sine parts of the tail. -/
theorem harmonic_tail (M : ℕ) {x y : ℕ → Ω → ℝ} (hx : ∀ j, Measurable (x j))
    (hy : ∀ j, Measurable (y j))
    (dx : ∀ j, Shift P low (x j) b) (ex : ∀ j, Shift P low (-(x j)) b)
    (dy : ∀ j, Shift P low (y j) b) (ey : ∀ j, Shift P low (-(y j)) b)
    (hm : Measurable low) {F : A → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, (halfTail M x ω + halfTail M y ω) * F (low ω) ∂P) ≤
      ENNReal.ofReal (4 * Real.pi * Real.exp b / (M + 1)) * ∫⁻ ω, F (low ω) ∂P := by
  simp_rw [add_mul]
  rw [lintegral_add_left (f := fun ω => halfTail M x ω * F (low ω))
    ((measurable_halfTail M hx).mul (hF.comp hm))]
  refine (add_le_add (halfTail_bound M hx dx ex hm hF)
    (halfTail_bound M hy dy ey hm hF)).trans ?_
  rw [← two_mul, show 4 * Real.pi * Real.exp b / ((M : ℝ) + 1) =
    2 * (Real.pi / (M + 1) * (2 * Real.exp b)) by ring]
  simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi / ((M : ℝ) + 1)),
    ENNReal.ofReal_ofNat, mul_assoc, le_refl]



/-- The constant in the exponential moment for the two translations
±e/q², with q the boundary charge, s the speed and r the perimeter exponent. -/
def momentCost (q s r : ℝ) := (1 / 2 + Real.sqrt 2 * s * (3 + |r|)) / q ^ 2

/-- From the explicit translation formula with bounded mark sum and bounded
log-perimeter, construct one of the two shifts used in the moment estimate.
Use ξ or -ξ as appropriate. -/
def Shift.of_translation {q s r m : ℝ} (hs : 0 ≤ s) (T : Ω → Ω) (L : Ω → ℝ)
    (hT : Measurable T) (hξ : Measurable ξ) (hL : Measurable L)
    (hp : ∀ ω, 0 < L ω) (hl : ∀ ω, low (T ω) = low ω)
    (hm : |m| ≤ 3 * Real.sqrt 2 / q ^ 2)
    (hb : ∀ ω, |Real.log (L ω)| ≤ s * Real.sqrt 2 / q ^ 2)
    (ht : P.map T = P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (ξ ω - 1 / (2 * q ^ 2) - s * m) * (L ω) ^ r))) :
    Shift P low ξ (momentCost q s r) where
  T := T
  D := fun ω => ENNReal.ofReal (Real.exp (ξ ω - 1 / (2 * q ^ 2) - s * m) * (L ω) ^ r)
  mT := hT
  mD := by fun_prop
  preserve := hl
  translate := ht
  lower := by
    intro ω
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_log (Real.rpow_pos_of_pos (hp ω) r), Real.log_rpow (hp ω),
      ← Real.exp_add, Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) hs
    have h₂ := mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg r)
    rw [← abs_mul] at h₂
    have h₃ := (abs_le.mp h₂).1
    unfold momentCost
    simp only [div_eq_mul_inv, mul_inv_rev] at h₁ h₃ ⊢
    linarith



/-- A Parseval comparison turns the two series into a bound for a
nonnegative observable, under the actual tilted probability. The observable
can be the squared norm of the discarded harmonic part. -/
theorem tilted_tail (M : ℕ) {x y : ℕ → Ω → ℝ} (hx : ∀ j, Measurable (x j))
    (hy : ∀ j, Measurable (y j))
    (dx : ∀ j, Shift P low (x j) b) (ex : ∀ j, Shift P low (-(x j)) b)
    (dy : ∀ j, Shift P low (y j) b) (ey : ∀ j, Shift P low (-(y j)) b)
    (hm : Measurable low) {F : A → ℝ≥0∞} (hF : Measurable F)
    (hp : IsProbabilityMeasure (P.withDensity (fun ω => F (low ω))))
    {R : Ω → ℝ≥0∞} (hR : ∀ᵐ ω ∂P, R ω ≤ halfTail M x ω + halfTail M y ω) :
    (∫⁻ ω, R ω ∂P.withDensity (fun ω => F (low ω))) ≤
      ENNReal.ofReal (4 * Real.pi * Real.exp b / (M + 1)) := by
  have hu := hp.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have ht := harmonic_tail M hx hy dx ex dy ey hm hF
  rw [hu, mul_one] at ht
  refine (lintegral_mono_ae ((withDensity_absolutelyContinuous P
    (fun ω => F (low ω))).ae_le hR)).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun ω => F (low ω)) from hF.comp hm)
    ((measurable_halfTail M hx).add (measurable_halfTail M hy))]
  simp only [Pi.mul_apply, mul_comm (F _)]
  exact ht

open Filter Topology in
/-- A common cost b makes the estimate vanish at any relative cutoff rates. -/
theorem tail_tendsto {ι : Type*} {l : Filter ι} {M : ι → ℕ}
    (hM : Tendsto M l atTop) {R : ι → ℝ≥0∞}
    (hR : ∀ i, R i ≤ ENNReal.ofReal (4 * Real.pi * Real.exp b / (M i + 1))) :
    Tendsto R l (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hM
  have h' : Tendsto (fun i => (M i : ℝ) + 1) l atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) h
  have h'' := (tendsto_const_nhds (x := 4 * Real.pi * Real.exp b)).div_atTop h'
  have hn := ENNReal.tendsto_ofReal h''
  rw [ENNReal.ofReal_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun _ => zero_le _) hR

end DiskDet.ModeChange
