import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! # Smooth coefficient probes on the disk

The real and imaginary parts of the positive integer powers of z are
orthogonal for any continuous radial weight. Taking a smooth weight
supported inside the disk gives compactly supported dual tests for the
normalized harmonic modes, including a separate probe for the constant.
-/

open MeasureTheory Metric
open scoped ComplexConjugate ContDiff

namespace DiskDet.HarmonicMoments
noncomputable section

/-- The normalized harmonic basis, ordered by increasing degree with
cosine before sine. The index starts at zero, the degree at one. -/
def harmonicMode (j : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) *
    (if j % 2 = 0 then (z ^ (j / 2 + 1)).re else (z ^ (j / 2 + 1)).im)

/-- A continuous real radial weight on the plane. Only the values inside
the disk affect the inner products. -/
structure Radial (w : ℂ → ℝ) : Prop where
  cont : Continuous w
  invariant : ∀ (u : Circle) (z : ℂ), w ((u : ℂ) * z) = w z

variable {w : ℂ → ℝ}

private theorem disk_integrable {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Continuous f) : Integrable f (volume.restrict (ball (0 : ℂ) 1)) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall

private theorem rotate_integral (u : Circle) (f : ℂ → ℂ) :
    (∫ z in ball (0 : ℂ) 1, f ((u : ℂ) * z)) = ∫ z in ball (0 : ℂ) 1, f z := by
  have hp := (rotation u).measurePreserving.restrict_preimage
    (isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet
  have he : (rotation u) ⁻¹' ball (0 : ℂ) 1 = ball 0 1 := by
    ext z
    simp only [Set.mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  rw [he] at hp
  exact hp.integral_comp (rotation u).toMeasurableEquiv.measurableEmbedding f

private theorem half_turn {n : ℕ} (hn : 0 < n) : ∃ u : Circle, (u : ℂ) ^ n = -1 := by
  refine ⟨Circle.exp (Real.pi / n), ?_⟩
  rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity), Complex.exp_pi_mul_I]

private theorem angle_difference {n m : ℕ} (hne : n ≠ m) :
    ∃ u : Circle, (u : ℂ) ^ n * conj ((u : ℂ) ^ m) = -1 := by
  wlog h : m < n generalizing m n
  · obtain ⟨u, hu⟩ := this hne.symm (by omega)
    refine ⟨u, ?_⟩
    simpa only [map_mul, starRingEnd_self_apply, map_neg, map_one, mul_comm]
      using congrArg (conj : ℂ → ℂ) hu
  obtain ⟨u, hu⟩ := half_turn (show 0 < n - m by omega)
  refine ⟨u, ?_⟩
  have he : (u : ℂ) ^ n = -1 * (u : ℂ) ^ m := by
    rw [← hu, ← pow_add, Nat.sub_add_cancel h.le]
  rw [he, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_pow, Circle.norm_coe, one_pow, one_pow, Complex.ofReal_one, mul_one]

private theorem zero_by_rotation (f : ℂ → ℂ) (u : Circle)
    (h : ∀ z, f ((u : ℂ) * z) = -f z) :
    (∫ z in ball (0 : ℂ) 1, f z) = 0 := by
  have he := rotate_integral u f
  simp_rw [h, integral_neg] at he
  exact (neg_eq_self ℂ ℂ).mp he

/-- Complex monomials have zero weighted integral in positive degrees. -/
theorem power_zero (hw : Radial w) {n : ℕ} (hn : 0 < n) :
    (∫ z in ball (0 : ℂ) 1, (w z : ℂ) * z ^ n) = 0 := by
  obtain ⟨u, hu⟩ := half_turn hn
  apply zero_by_rotation _ u
  intro z
  rw [hw.invariant, mul_pow, hu]
  ring

/-- Distinct complex monomials are orthogonal for a radial weight. -/
theorem orthogonal_complex (hw : Radial w) {n m : ℕ} (hne : n ≠ m) :
    (∫ z in ball (0 : ℂ) 1, (w z : ℂ) * (z ^ n * conj (z ^ m))) = 0 := by
  obtain ⟨u, hu⟩ := angle_difference hne
  apply zero_by_rotation _ u
  intro z
  rw [hw.invariant, mul_pow, mul_pow, map_mul, mul_mul_mul_comm, hu]
  ring

private def cosMode (n : ℕ) (z : ℂ) : ℝ := (z ^ n).re
private def sinMode (n : ℕ) (z : ℂ) : ℝ := (z ^ n).im

private theorem cos_smooth (n : ℕ) : ContDiff ℝ ∞ (cosMode n) :=
  Complex.reCLM.contDiff.comp (contDiff_id.pow n)

private theorem sin_smooth (n : ℕ) : ContDiff ℝ ∞ (sinMode n) :=
  Complex.imCLM.contDiff.comp (contDiff_id.pow n)

theorem harmonic_smooth (j : ℕ) : ContDiff ℝ ∞ (harmonicMode j) := by
  unfold harmonicMode
  by_cases h : j % 2 = 0
  · simp only [if_pos h]
    exact contDiff_const.mul (cos_smooth _)
  · simp only [if_neg h]
    exact contDiff_const.mul (sin_smooth _)

private def moment (w f g : ℂ → ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, w z * (f z * g z)

private theorem moment_swap (w f g : ℂ → ℝ) : moment w f g = moment w g f := by
  unfold moment
  simp_rw [mul_comm (f _) (g _)]

private theorem moment_integrable (hw : Radial w) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Integrable (fun z => w z * (f z * g z)) (volume.restrict (ball (0 : ℂ) 1)) :=
  disk_integrable (hw.cont.mul (hf.continuous.mul hg.continuous))

private theorem real_imag_zero (hw : Radial w) {f : ℂ → ℂ} (hf : Continuous f)
    (hz : (∫ z in ball (0 : ℂ) 1, (w z : ℂ) * f z) = 0) :
    (∫ z in ball (0 : ℂ) 1, w z * (f z).re) = 0 ∧
    (∫ z in ball (0 : ℂ) 1, w z * (f z).im) = 0 := by
  have hi := disk_integrable ((Complex.continuous_ofReal.comp hw.cont).mul hf)
  have hr := integral_re hi
  have him := integral_im hi
  simp only [Function.comp_def, RCLike.re_to_complex, RCLike.im_to_complex, hz,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, Complex.zero_re, Complex.zero_im] at hr him
  exact ⟨hr,him⟩

private theorem direct_relations (hw : Radial w) (n m : ℕ) (h : 0 < n + m) :
    moment w (cosMode n) (cosMode m) = moment w (sinMode n) (sinMode m) ∧
    moment w (cosMode n) (sinMode m) + moment w (sinMode n) (cosMode m) = 0 := by
  have hi := power_zero hw h
  simp_rw [pow_add] at hi
  obtain ⟨hr, him⟩ := real_imag_zero hw (f := fun z => z ^ n * z ^ m) (by fun_prop) hi
  simp only [Complex.mul_re, Complex.mul_im, mul_sub, mul_add] at hr him
  erw [integral_sub (moment_integrable hw (cos_smooth n) (cos_smooth m))
    (moment_integrable hw (sin_smooth n) (sin_smooth m))] at hr
  erw [integral_add (moment_integrable hw (cos_smooth n) (sin_smooth m))
    (moment_integrable hw (sin_smooth n) (cos_smooth m))] at him
  exact ⟨sub_eq_zero.mp hr,him⟩

private theorem conjugate_relations (hw : Radial w) (n m : ℕ) (h : n ≠ m) :
    moment w (cosMode n) (cosMode m) + moment w (sinMode n) (sinMode m) = 0 ∧
    moment w (cosMode n) (sinMode m) = moment w (sinMode n) (cosMode m) := by
  obtain ⟨hr, him⟩ := real_imag_zero hw (f := fun z => z ^ n * conj (z ^ m))
    (by fun_prop) (orthogonal_complex hw h)
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, mul_add] at hr him
  erw [integral_add (moment_integrable hw (cos_smooth n) (cos_smooth m))
    (moment_integrable hw (sin_smooth n) (sin_smooth m))] at hr
  erw [integral_add (moment_integrable hw (cos_smooth n) (sin_smooth m)).neg
    (moment_integrable hw (sin_smooth n) (cos_smooth m)), integral_neg] at him
  exact ⟨hr, (neg_add_eq_zero.mp him)⟩

private theorem moment_cases (hw : Radial w) {n m : ℕ} (hne : n ≠ m) :
    moment w (cosMode n) (cosMode m) = 0 ∧ moment w (sinMode n) (sinMode m) = 0 ∧
    moment w (cosMode n) (sinMode m) = 0 ∧ moment w (sinMode n) (cosMode m) = 0 := by
  obtain ⟨ha, hb⟩ := direct_relations hw n m (by omega)
  obtain ⟨hc, hd⟩ := conjugate_relations hw n m hne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private theorem same_mix (hw : Radial w) {n : ℕ} (hn : 0 < n) :
    moment w (cosMode n) (sinMode n) = 0 := by
  have h := (direct_relations hw n n (by omega)).2
  rw [moment_swap w (sinMode n) (cosMode n)] at h
  linarith

private def trig (i : ℕ) : ℂ → ℝ :=
  if i % 2 = 0 then cosMode (i / 2 + 1) else sinMode (i / 2 + 1)

private def scale (i : ℕ) : ℝ := Real.sqrt (2 / ((i / 2 + 1 : ℕ) : ℝ))

private theorem mode_eq (i : ℕ) (z : ℂ) :
    harmonicMode i z = scale i * trig i z := by
  by_cases h : i % 2 = 0 <;> simp [harmonicMode, scale, trig, h, cosMode, sinMode]

private theorem trig_moment_ne (hw : Radial w) {i j : ℕ} (hij : i ≠ j) :
    moment w (trig i) (trig j) = 0 := by
  unfold trig
  by_cases h : i / 2 + 1 = j / 2 + 1
  · have hm := same_mix hw (Nat.succ_pos (j / 2))
    have hm' := (moment_swap w (sinMode (j / 2 + 1)) (cosMode (j / 2 + 1))).trans hm
    rw [h]
    split_ifs <;> first | exact hm | exact hm' | omega
  · obtain ⟨ha, hb, hc, hd⟩ := moment_cases hw h
    split_ifs <;> assumption

private theorem harmonic_moment (w : ℂ → ℝ) (i j : ℕ) :
    moment w (harmonicMode i) (harmonicMode j) =
      (scale i * scale j) * moment w (trig i) (trig j) := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [mode_eq, mode_eq]
  ring

/-- Orthogonality of the cosine and sine modes at distinct indices. -/
theorem harmonic_weighted_orthogonal (hw : Radial w) {i j : ℕ} (hij : i ≠ j) :
    (∫ z in ball (0 : ℂ) 1, w z * (harmonicMode i z * harmonicMode j z)) = 0 := by
  change moment w (harmonicMode i) (harmonicMode j) = 0
  rw [harmonic_moment, trig_moment_ne hw hij, mul_zero]

/-- In particular the modes are orthogonal for plane Lebesgue measure. -/
theorem harmonic_orthogonal {i j : ℕ} (hij : i ≠ j) :
    (∫ z in ball (0 : ℂ) 1, harmonicMode i z * harmonicMode j z) = 0 := by
  simpa only [one_mul] using harmonic_weighted_orthogonal (w := fun _ => 1)
    ⟨continuous_const, fun _ _ => rfl⟩ hij

/-- Every nonconstant mode has zero mean against a radial weight. -/
theorem harmonic_weighted_mean (hw : Radial w) (j : ℕ) :
    (∫ z in ball (0 : ℂ) 1, w z * harmonicMode j z) = 0 := by
  have h : moment w (cosMode 0) (trig j) = 0 := by
    obtain ⟨ha, _, hc, _⟩ := moment_cases hw (show 0 ≠ j / 2 + 1 by omega)
    unfold trig
    split <;> assumption
  calc
    _ = scale j * moment w (cosMode 0) (trig j) := by
      unfold moment
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [mode_eq]
      simp only [cosMode, pow_zero, Complex.one_re, one_mul]
      ring
    _ = _ := by rw [h, mul_zero]

/-- A radial cutoff, identically one near the origin and zero at
radii at least one half. -/
def bump (z : ℂ) : ℝ := Real.smoothTransition (2 - 8 * ‖z‖ ^ 2)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (ContDiff.norm_sq ℝ contDiff_id)))

theorem bump_radial : Radial bump := by
  refine ⟨bump_smooth.continuous, ?_⟩
  intro u z
  unfold bump
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem bump_support : tsupport bump ⊆ closedBall (0 : ℂ) (1 / 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra! hh
  apply hz
  exact Real.smoothTransition.zero_iff_nonpos.mpr (by nlinarith)

theorem bump_compact : HasCompactSupport bump :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) bump_support

private theorem bump_outside (z : ℂ) (hz : z ∉ ball (0 : ℂ) 1) : bump z = 0 := by
  rw [mem_ball_zero_iff, not_lt] at hz
  exact Real.smoothTransition.zero_iff_nonpos.mpr (by nlinarith)

private theorem cos_moment_pos (n : ℕ) : 0 < moment bump (cosMode n) (cosMode n) := by
  unfold moment
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [bump_outside z hz, zero_mul])]
  have hc := bump_radial.cont.mul ((cos_smooth n).continuous.mul (cos_smooth n).continuous)
  refine integral_pos_of_integrable_nonneg_nonzero (x := ((1 / 4 : ℝ) : ℂ)) hc
    (hc.integrable_of_hasCompactSupport bump_compact.mul_right) ?_ ?_
  · intro z
    exact mul_nonneg (Real.smoothTransition.nonneg _) (mul_self_nonneg _)
  · have h : bump ((1 / 4 : ℝ) : ℂ) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    unfold cosMode
    rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity

theorem bump_integral_pos : 0 < ∫ z in ball (0 : ℂ) 1, bump z := by
  simpa [moment, cosMode] using cos_moment_pos 0

theorem harmonic_diagonal_pos (j : ℕ) :
    0 < ∫ z in ball (0 : ℂ) 1, bump z * (harmonicMode j z * harmonicMode j z) := by
  change 0 < moment bump (harmonicMode j) (harmonicMode j)
  rw [harmonic_moment]
  have hs : 0 < scale j := by unfold scale; positivity
  refine mul_pos (mul_pos hs hs) ?_
  unfold trig
  split
  · exact cos_moment_pos _
  · rw [← (direct_relations bump_radial _ _ (by omega)).1]
    exact cos_moment_pos _

/-- Smooth coefficient probe for the j-th normalized mode. -/
def harmonicTest (j : ℕ) (z : ℂ) : ℝ :=
  (bump z * harmonicMode j z) *
    (∫ u in ball (0 : ℂ) 1, bump u * (harmonicMode j u * harmonicMode j u))⁻¹

/-- Smooth coefficient probe for the constant. -/
def constantTest (z : ℂ) : ℝ := bump z * (∫ u in ball (0 : ℂ) 1, bump u)⁻¹

theorem harmonicTest_smooth (j : ℕ) : ContDiff ℝ ∞ (harmonicTest j) :=
  (bump_smooth.mul (harmonic_smooth j)).mul contDiff_const

theorem constantTest_smooth : ContDiff ℝ ∞ constantTest :=
  bump_smooth.mul contDiff_const

theorem harmonicTest_compact (j : ℕ) : HasCompactSupport (harmonicTest j) :=
  (bump_compact.mul_right (f' := harmonicMode j)).mul_right

theorem constantTest_compact : HasCompactSupport constantTest :=
  bump_compact.mul_right

theorem harmonicTest_support (j : ℕ) : tsupport (harmonicTest j) ⊆ ball (0 : ℂ) 1 := by
  unfold harmonicTest
  exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans
    (bump_support.trans (closedBall_subset_ball (by norm_num))))

theorem constantTest_support : tsupport constantTest ⊆ ball (0 : ℂ) 1 := by
  unfold constantTest
  exact tsupport_mul_subset_left.trans
    (bump_support.trans (closedBall_subset_ball (by norm_num)))

/-- Biorthogonality for all positive frequencies and both parities. -/
theorem harmonic_pairing (i j : ℕ) :
    (∫ z in ball (0 : ℂ) 1, harmonicMode i z * harmonicTest j z) =
      if i = j then 1 else 0 := by
  calc
    _ = (∫ z in ball (0 : ℂ) 1, bump z * (harmonicMode i z * harmonicMode j z)) *
          (∫ z in ball (0 : ℂ) 1, bump z * (harmonicMode j z * harmonicMode j z))⁻¹ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      unfold harmonicTest
      ring
    _ = _ := by
      split
      next h =>
        subst i
        exact mul_inv_cancel₀ (harmonic_diagonal_pos j).ne'
      next h =>
        rw [harmonic_weighted_orthogonal bump_radial h, zero_mul]

theorem constant_pairing : (∫ z in ball (0 : ℂ) 1, constantTest z) = 1 := by
  unfold constantTest
  rw [integral_mul_const, mul_inv_cancel₀ bump_integral_pos.ne']

theorem constant_harmonic_pairing (j : ℕ) :
    (∫ z in ball (0 : ℂ) 1, harmonicTest j z) = 0 := by
  unfold harmonicTest
  rw [integral_mul_const, harmonic_weighted_mean bump_radial j, zero_mul]

theorem harmonic_constant_pairing (i : ℕ) :
    (∫ z in ball (0 : ℂ) 1, harmonicMode i z * constantTest z) = 0 := by
  unfold constantTest
  simp_rw [← mul_assoc, mul_comm (harmonicMode i _) (bump _)]
  rw [integral_mul_const, harmonic_weighted_mean bump_radial i, zero_mul]

end
end DiskDet.HarmonicMoments
