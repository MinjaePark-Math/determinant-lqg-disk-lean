import DiskDet.HarmonicMass
import DiskDet.HarmonicMoments
import DiskDet.DiskRemainder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Parseval identities for the harmonic coordinates on the disk

The nonnegative extended-real sums in the last result are the very same
ones used in the estimate for a disk under the changed law. Two-sided
translation estimates ensure almost-sure convergence of the planar L² series.
-/

open MeasureTheory Filter Topology
open scoped Real RealInnerProductSpace ENNReal

noncomputable section
namespace DiskDet.HarmonicMass

abbrev Plane := Lp ℝ 2 (volume : Measure ℂ)

theorem planeMode_orthogonal {i j : ℕ} (hij : i ≠ j) :
    ⟪planeMode i, planeMode j⟫ = 0 := by
  rw [planeMode, planeMode, plane_inner]
  exact HarmonicMoments.harmonic_orthogonal hij

/-- A linear combination in planar L² of arbitrary finitely many modes. -/
theorem norm_sum_sq (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ j ∈ s, a j • planeMode j‖ ^ 2 =
      ∑ j ∈ s, a j ^ 2 *
        (π / ((((j / 2 : ℕ) : ℝ) + 1) * (((j / 2 : ℕ) : ℝ) + 2))) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, planeMode_norm_sq, mode_mass]
  intro j _ hji
  rw [real_inner_smul_left, real_inner_smul_right, planeMode_orthogonal hji.symm]
  ring

private theorem sum_ae (s : Finset ℕ) (a : ℕ → ℝ) :
    (⇑(∑ j ∈ s, a j • planeMode j)) =ᵐ[volume]
      (Metric.ball (0 : ℂ) 1).indicator (fun z => ∑ j ∈ s, a j * mode j z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact Lp.coeFn_zero ℝ 2 (volume : Measure ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • planeMode i) (∑ j ∈ s, a j • planeMode j), ih,
      Lp.coeFn_smul (a i) (planeMode i), plane_ae (mode i) (continuous_mode i)] with z h₁ h₂ h₃ h₄
    change planeMode i z = _ at h₄
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, smul_eq_mul]
    by_cases h : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [h]

/-- Finite Parseval identity on the open unit disk, for any selected set of
cosine and sine coordinates and arbitrary real coefficients. -/
theorem finite_parseval (s : Finset ℕ) (a : ℕ → ℝ) :
    (∫ z in Metric.ball (0 : ℂ) 1, (∑ j ∈ s, a j * mode j z) ^ 2) =
      ∑ j ∈ s, a j ^ 2 *
        (π / ((((j / 2 : ℕ) : ℝ) + 1) * (((j / 2 : ℕ) : ℝ) + 2))) := by
  have hc : Continuous (fun z => ∑ j ∈ s, a j * mode j z) :=
    continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_mode j))
  have he : plane (fun z => ∑ j ∈ s, a j * mode j z) hc = ∑ j ∈ s, a j • planeMode j :=
    Lp.ext ((plane_ae _ hc).trans (sum_ae s a).symm)
  rw [← plane_norm_sq _ hc, he, norm_sum_sq]

/-- For an L²-convergent expansion, the exact mass of every tail is a
series of the squares of its individual modal coefficients. -/
theorem parseval_series (M : ℕ) (a : ℕ → ℝ) {H : Plane}
    (h : HasSum (fun j : ℕ => a j • planeMode j) H) :
    HasSum (fun k : ℕ => a (k + 2*M) ^ 2 *
      (π / (((((k + 2*M) / 2 : ℕ) : ℝ) + 1) * ((((k + 2*M) / 2 : ℕ) : ℝ) + 2))))
      (‖H - ∑ j ∈ Finset.range (2*M), a j • planeMode j‖ ^ 2) := by
  let R := H - ∑ j ∈ Finset.range (2*M), a j • planeMode j
  have ht : HasSum (fun k => a (k + 2*M) • planeMode (k + 2*M)) R := by
    apply (hasSum_nat_add_iff (f := fun j : ℕ => a j • planeMode j) (2*M)).mpr
    unfold R
    rwa [sub_add_cancel]
  have ht' : Tendsto (fun s : Finset ℕ => ∑ k ∈ s, a (k + 2*M) • planeMode (k + 2*M))
      atTop (𝓝 R) := ht
  refine (ht'.norm.pow 2).congr' (Eventually.of_forall fun s => ?_)
  have he := norm_sum_sq (s.image (fun k => k + 2*M)) a
  rw [Finset.sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h),
      Finset.sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)] at he
  exact he

/-- The two nonnegative series coincide with the exact squared norm in
the probabilistic tail bound. No interchange of signed random sums is needed. -/
theorem tail_parseval {Ω : Type*} (M : ℕ) (a : ℕ → Ω → ℝ) (ω : Ω) {H : Plane}
    (h : HasSum (fun j : ℕ => a j ω • planeMode j) H) :
    ENNReal.ofReal (‖H - ∑ j ∈ Finset.range (2*M), a j ω • planeMode j‖ ^ 2) =
      ModeChange.halfTail M (fun k => a (2*k + 2*M)) ω +
      ModeChange.halfTail M (fun k => a (2*k + 1 + 2*M)) ω := by
  have hp := parseval_series M (fun j => a j ω) h
  rw [← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (by intro n; positivity) hp.summable,
    ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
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

/-- Orthogonality turns summability of the weighted scalar squares into
unconditional convergence of the expansion in planar L². -/
theorem summable_series (a : ℕ → ℝ)
    (hs : Summable fun j => a j ^ 2 * ‖planeMode j‖ ^ 2) :
    Summable (fun j => a j • planeMode j) := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨s, h⟩ := summable_iff_vanishing_norm.mp hs (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have he := h t ht
  simp only [planeMode_norm_sq, mode_mass, Real.norm_eq_abs] at he
  have he' := (le_abs_self _).trans_lt he
  rw [← norm_sum_sq] at he'
  exact lt_of_pow_lt_pow_left₀ 2 hε.le he'

open ModeChange

/-- The two translation bounds alone imply almost-sure L² convergence.
The proof uses the scalar second moments and the exact total area mass.
The random coefficients need not be independent. -/
theorem summable_ae {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : ℝ} {low : Ω → A}
    {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j)) (hl : Measurable low)
    (d : ∀ j, Shift P low (a j) b) (e : ∀ j, Shift P low (-(a j)) b) :
    ∀ᵐ ω ∂P, Summable (fun j => a j ω • planeMode j) := by
  let W := fun j ω => ENNReal.ofReal (a j ω ^ 2 * ‖planeMode j‖ ^ 2)
  have hw (j) : Measurable (W j) := by unfold W; fun_prop
  have hb (j) : (∫⁻ ω, W j ω ∂P) ≤
      2 * ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (‖planeMode j‖ ^ 2) := by
    have h := (d j).square_moment (e j) hl (ha j)
      (show Measurable (fun _ : A => (1 : ℝ≥0∞)) from measurable_const)
    simp only [W, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_right (by simpa using h) (zero_le _)
  have hf : (∫⁻ ω, ∑' j, W j ω ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hw j).aemeasurable)]
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) plane_summable]
    finiteness
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hw) hf] with ω hω
  apply summable_series
  have hs := ENNReal.summable_toReal hω.ne
  simpa only [W, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deterministic comparison needed for the change of the boundary charge.
T is the continuous map from planar L² to the observed space. G and G₀
are the full and the retained bulk fields. -/
theorem projection_compare {Ω : Type*} (T : Plane →L[ℝ] E) (M : ℕ) (a : ℕ → Ω → ℝ)
    (ω : Ω) {H : Plane} (h : HasSum (fun j : ℕ => a j ω • planeMode j) H)
    (G G₀ : E) :
    ENNReal.ofReal (dist (G₀ + T (∑ j ∈ Finset.range (2*M), a j ω • planeMode j))
      (G + T H) ^ 2) ≤
      ENNReal.ofReal (2 * dist G₀ G ^ 2) + ENNReal.ofReal (2 * ‖T‖ ^ 2) *
        (halfTail M (fun k => a (2*k + 2*M)) ω + halfTail M (fun k => a (2*k + 1 + 2*M)) ω) := by
  let S := ∑ j ∈ Finset.range (2*M), a j ω • planeMode j
  have hb : dist (G₀ + T S) (G + T H) ≤ dist G₀ G + ‖T‖ * ‖H - S‖ := by
    rw [dist_eq_norm, add_sub_add_comm, ← map_sub, dist_eq_norm, norm_sub_rev H S]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (T.le_opNorm _))
  rw [← tail_parseval M a ω h, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ‖T‖ ^ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ dist_nonneg hb 2).trans ?_
  change (dist G₀ G + ‖T‖ * ‖H - S‖)^2 ≤ 2 * dist G₀ G ^ 2 + 2 * ‖T‖^2 * ‖H - S‖^2
  nlinarith [sq_nonneg (dist G₀ G - ‖T‖ * ‖H - S‖)]

/-- Build the remainder data from an L² series and shifts of its discarded
coordinates. The norm comparison follows from Parseval and continuity of T. -/
def remainder_of_series {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {b : ℝ} {low : Ω → A} (T : Plane →L[ℝ] E)
    (M : ℕ) (a : ℕ → Ω → ℝ) (ha : ∀ j, Measurable (a j))
    (H : Ω → Plane) (hH : ∀ᵐ ω ∂P, HasSum (fun j => a j ω • planeMode j) (H ω))
    (G G₀ : Ω → E) (hm : Measurable G) (hm₀ : Measurable G₀)
    (hind : ProbabilityTheory.IndepFun (fun ω => ENNReal.ofReal (2 * dist (G₀ ω) (G ω) ^ 2)) low P)
    (d : ∀ j, Shift P low (a (j + 2*M)) b)
    (e : ∀ j, Shift P low (-(a (j + 2*M))) b) :
    Remainder P M low (fun ω => G ω + T (H ω))
      (fun ω => G₀ ω + T (∑ j ∈ Finset.range (2*M), a j ω • planeMode j)) b (2 * ‖T‖ ^ 2) where
  bulk := fun ω => ENNReal.ofReal (2 * dist (G₀ ω) (G ω) ^ 2)
  bulk_meas := by fun_prop
  independent := hind
  x := fun k => a (2*k + 2*M)
  y := fun k => a (2*k + 1 + 2*M)
  mx := fun _ => ha _
  my := fun _ => ha _
  dx := fun k => d (2*k)
  ex := fun k => e (2*k)
  dy := fun k => d (2*k + 1)
  ey := fun k => e (2*k + 1)
  compare := hH.mono fun ω h => projection_compare T M a ω h (G ω) (G₀ ω)

/-- Identify the L² realization with an actual harmonic expansion from
interior pointwise convergence. Values at boundary points are immaterial. -/
theorem identify_series (a : ℕ → ℝ) (f : ℂ → ℝ) {H : Plane}
    (hH : HasSum (fun j => a j • planeMode j) H)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n => ∑ j ∈ Finset.range n, a j * mode j z) atTop (𝓝 (f z))) :
    H =ᵐ[volume] (Metric.ball (0 : ℂ) 1).indicator f := by
  obtain ⟨u, hu, he⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hH.tendsto_sum_nat).exists_seq_tendsto_ae
  filter_upwards [he, ae_all_iff.mpr (fun n => sum_ae (Finset.range n) a)] with z hz h
  apply tendsto_nhds_unique hz
  by_cases hm : z ∈ Metric.ball (0 : ℂ) 1
  · rw [Set.indicator_of_mem hm]
    apply ((hf z hm).comp hu.tendsto_atTop).congr'
    exact Eventually.of_forall fun n => by
      simpa only [Function.comp_apply, Set.indicator_of_mem hm] using (h (u n)).symm
  · rw [Set.indicator_of_notMem hm]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simpa only [Set.indicator_of_notMem hm] using (h (u n)).symm

/-- Given the two translation laws and a pointwise harmonic expansion,
the observed harmonic function is itself in L² almost surely and its
Fourier series converges there, with no boundary regularity assumption. -/
theorem realize_ae {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : ℝ} {low : Ω → A}
    {a : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j)) (hl : Measurable low)
    (d : ∀ j, Shift P low (a j) b) (e : ∀ j, Shift P low (-(a j)) b)
    (f : Ω → ℂ → ℝ)
    (hf : ∀ᵐ ω ∂P, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n => ∑ j ∈ Finset.range n, a j ω * mode j z) atTop (𝓝 (f ω z))) :
    ∀ᵐ ω ∂P, ∃ H : Plane, HasSum (fun j => a j ω • planeMode j) H ∧
      H =ᵐ[volume] (Metric.ball (0 : ℂ) 1).indicator (f ω) := by
  filter_upwards [summable_ae ha hl d e, hf] with ω hω h
  exact ⟨_, hω.hasSum, identify_series (fun j => a j ω) (f ω) hω.hasSum h⟩

end DiskDet.HarmonicMass
