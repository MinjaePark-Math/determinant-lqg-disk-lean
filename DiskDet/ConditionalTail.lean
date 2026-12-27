import DiskDet.HarmonicParseval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Conditional harmonic moment and tail estimates

Test the integrated translation bounds against indicators of low-mode
events, then use the order characterization of conditional expectations.
All assertions about a version of a conditional expectation hold almost surely.
-/

open MeasureTheory
open scoped ENNReal Real
noncomputable section
namespace DiskDet.ModeChange

variable {Ω A : Type*} [MeasurableSpace Ω] [mA : MeasurableSpace A]
    {P : Measure Ω} [IsFiniteMeasure P] {low : Ω → A} {ξ : Ω → ℝ} {b : ℝ}

/-- An integrated nonnegative bound against every measurable weight of the
retained coordinates gives a bound on their conditional expectation.
The estimate with weight one gives integrability as part of the conclusion. -/
theorem condExp_bound {Y : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hl : Measurable low)
    (hY : AEStronglyMeasurable Y P) (hn : ∀ ω, 0 ≤ Y ω)
    (h : ∀ {F : A → ℝ≥0∞}, Measurable F →
      (∫⁻ ω, ENNReal.ofReal (Y ω) * F (low ω) ∂P) ≤
        ENNReal.ofReal C * ∫⁻ ω, F (low ω) ∂P) :
    Integrable Y P ∧ ∀ᵐ ω ∂P, P[Y | MeasurableSpace.comap low mA] ω ≤ C := by
  have hset (s : Set Ω) (hs : MeasurableSet[MeasurableSpace.comap low mA] s) :
      (∫⁻ ω in s, ENNReal.ofReal (Y ω) ∂P) ≤ ENNReal.ofReal C * P s := by
    obtain ⟨t,ht,rfl⟩ := hs
    have he (ω : Ω) :
        ENNReal.ofReal (Y ω) * t.indicator (fun _ => (1 : ℝ≥0∞)) (low ω) =
          (low ⁻¹' t).indicator (fun v => ENNReal.ofReal (Y v)) ω := by
      by_cases hω : low ω ∈ t <;> simp [hω]
    have hi := h (F := t.indicator (fun _ => 1)) (measurable_const.indicator ht)
    simp only [he] at hi
    simp only [← Set.indicator_comp_right low, lintegral_indicator (hl ht),
      Function.comp_def, setLIntegral_const, one_mul] at hi
    exact hi
  have hi : Integrable Y P := by
    refine ⟨hY, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr ?_⟩
    have hu := hset Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hu
    exact hu.trans_lt (by finiteness)
  refine ⟨hi, ae_of_ae_trim hl.comap_le ?_⟩
  apply ae_le_of_forall_setIntegral_le
    (Integrable.trim hl.comap_le integrable_condExp stronglyMeasurable_condExp)
    (integrable_const C)
  intro s hs _
  rw [← setIntegral_trim hl.comap_le stronglyMeasurable_condExp hs,
    ← setIntegral_trim hl.comap_le stronglyMeasurable_const hs, setIntegral_condExp hl.comap_le hi hs,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) hY.restrict,
    setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (by finiteness) (hset s hs)

/-- C.3, single-coordinate conditional hyperbolic cosine bound. -/
theorem Shift.condExp_cosh (d : Shift P low ξ b) (e : Shift P low (-ξ) b)
    (hl : Measurable low) (hx : Measurable ξ) :
    Integrable (fun ω => Real.cosh (ξ ω)) P ∧
    ∀ᵐ ω ∂P, P[fun v => Real.cosh (ξ v) | MeasurableSpace.comap low mA] ω ≤ Real.exp b :=
  condExp_bound (Real.exp_pos _).le hl (by fun_prop) (fun _ => (Real.cosh_pos _).le)
    (fun hF => d.cosh_moment e hl hx hF)

/-- The conditional second moment with the same translation cost. -/
theorem Shift.condExp_square (d : Shift P low ξ b) (e : Shift P low (-ξ) b)
    (hl : Measurable low) (hx : Measurable ξ) :
    Integrable (fun ω => ξ ω ^ 2) P ∧
    ∀ᵐ ω ∂P, P[fun v => ξ v ^ 2 | MeasurableSpace.comap low mA] ω ≤ 2 * Real.exp b := by
  refine condExp_bound (by positivity) hl (by fun_prop) (fun _ => sq_nonneg _) ?_
  intro F hF
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact d.square_moment e hl hx hF

open HarmonicMass

/-- Conditional squared area norm of the high modes above degree M.
Only the discarded coordinates need the two translations. The coefficient
map determines a measurable version of the squared norm by Parseval. -/
theorem condExp_harmonic_tail (M : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j))
    (hl : Measurable low) {H : Ω → Plane}
    (hH : ∀ᵐ ω ∂P, HasSum (fun j => a j ω • planeMode j) (H ω))
    (d : ∀ j, Shift P low (a (j + 2*M)) b) (e : ∀ j, Shift P low (-(a (j + 2*M))) b) :
    Integrable (fun ω => ‖H ω - ∑ j ∈ Finset.range (2*M), a j ω • planeMode j‖ ^ 2) P ∧
    ∀ᵐ ω ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), a j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap low mA] ω ≤ 4 * π * Real.exp b / (M + 1) := by
  let x := fun k => a (2*k + 2*M)
  let y := fun k => a (2*k + 1 + 2*M)
  have hx : ∀ k, Measurable (x k) := fun _ => ha _
  have hy : ∀ k, Measurable (y k) := fun _ => ha _
  refine condExp_bound (by positivity) hl ?_ (fun _ => sq_nonneg _) ?_
  · apply ((measurable_halfTail M hx).add
      (measurable_halfTail M hy)).ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [hH] with ω h
    rw [← tail_parseval M a ω h, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro F hF
    refine le_trans (lintegral_mono_ae ?_) (harmonic_tail M hx hy
      (fun k => d (2*k)) (fun k => e (2*k))
      (fun k => d (2*k+1)) (fun k => e (2*k+1)) hl hF)
    filter_upwards [hH] with ω h
    exact le_of_eq (congrArg (· * F (low ω)) (tail_parseval M a ω h))

/-- Shifts of the discarded coordinates already suffice for convergence of
the entire planar L² series. The finitely many retained coefficients need
no moment hypothesis. -/
theorem summable_of_high_shifts (M : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j))
    (hl : Measurable low)
    (d : ∀ j, Shift P low (a (j + 2*M)) b) (e : ∀ j, Shift P low (-(a (j + 2*M))) b) :
    ∀ᵐ ω ∂P, Summable (fun j => a j ω ^ 2 * ‖planeMode j‖ ^ 2) := by
  let x := fun k => a (2*k + 2*M)
  let y := fun k => a (2*k + 1 + 2*M)
  have hx : ∀ k, Measurable (x k) := fun _ => ha _
  have hy : ∀ k, Measurable (y k) := fun _ => ha _
  have hb := harmonic_tail M hx hy (fun k => d (2*k)) (fun k => e (2*k))
    (fun k => d (2*k+1)) (fun k => e (2*k+1)) hl
    (show Measurable (fun _ : A => (1 : ℝ≥0∞)) from measurable_const)
  simp only [mul_one, lintegral_const, one_mul] at hb
  have hf := ae_lt_top ((measurable_halfTail M hx).add (measurable_halfTail M hy))
    (ne_top_of_le_ne_top (by finiteness) hb)
  filter_upwards [hf] with ω hω
  have he : (∑' j, ENNReal.ofReal (a (j+2*M) ω ^ 2 * ‖planeMode (j+2*M)‖ ^ 2)) =
      halfTail M x ω + halfTail M y ω := by
    simp_rw [planeMode_norm_sq, mode_mass]
    rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
    congr 1
    · apply tsum_congr
      intro k
      rw [show (2*k + 2*M)/2 = M+k by omega, Nat.cast_add,
        ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rfl
    · apply tsum_congr
      intro k
      rw [show (2*k + 1 + 2*M)/2 = M+k by omega, Nat.cast_add,
        ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      rfl
  apply (summable_nat_add_iff (2*M)).mp
  have hs := ENNReal.summable_toReal (he.trans_lt hω).ne
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using hs

/-- Conditional bound for the canonical harmonic series, now with no prior
almost sure convergence assumption. -/
theorem condExp_series_tail (M : ℕ) {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j))
    (hl : Measurable low)
    (d : ∀ j, Shift P low (a (j + 2*M)) b) (e : ∀ j, Shift P low (-(a (j + 2*M))) b) :
    let H := fun ω => ∑' j, a j ω • planeMode j
    (∀ᵐ ω ∂P, HasSum (fun j => a j ω • planeMode j) (H ω)) ∧
    Integrable (fun ω => ‖H ω - ∑ j ∈ Finset.range (2*M), a j ω • planeMode j‖ ^ 2) P ∧
    ∀ᵐ ω ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), a j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap low mA] ω ≤ 4 * π * Real.exp b / (M + 1) := by
  intro H
  have hs : ∀ᵐ ω ∂P, HasSum (fun j => a j ω • planeMode j) (H ω) :=
    (summable_of_high_shifts M ha hl d e).mono fun ω h =>
      (summable_series (fun j => a j ω) h).hasSum
  exact ⟨hs, condExp_harmonic_tail M ha hl hs d e⟩

end DiskDet.ModeChange
