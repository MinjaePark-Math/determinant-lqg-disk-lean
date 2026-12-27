import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # One boundary mark forces the boundary background charge to be at least two

The obstruction in the proof of Theorem `thm:uniform`. We work on the law
conditioned on a positive additive constant. The mark may depend on the
entire random field. We use Gaussian exponential moments and Fatou's lemma,
so only one almost surely weakly convergent subsequence of the radial chaos
approximations is needed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace DiskDet.UniformEmbedding
noncomputable section

open ProbabilityTheory

/-- Boundary points of the unit disk with their Borel sigma algebra. -/
abbrev Boundary := {z : ℂ // ‖z‖ = 1}

/-- Radially regularized circle chaos density at logarithmic scale `s` and field value `h`. -/
def weight (a s h : ℝ) : ℝ := Real.exp (a / 2 * h - a ^ 2 * s / 4)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every radial chaos density has expectation one under the one-point GFF law. -/
theorem mean_weight [IsProbabilityMeasure P] {s : ℝ} (hs : 0 ≤ s) {H : Ω → ℝ}
    (hH : P.map H = gaussianReal 0 (2 * s).toNNReal) (a : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (weight a s (H ω)) ∂P) = 1 := by
  have hi : Integrable (fun ω => Real.exp (a / 2 * H ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hH]
    exact Real.exp_pos _
  have hi' : Integrable (fun ω => weight a s (H ω)) P := by
    simpa only [weight, Real.exp_sub] using hi.div_const (Real.exp (a ^ 2 * s / 4))
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp only [weight, Real.exp_sub, integral_div]
  change ENNReal.ofReal (mgf H P (a / 2) / _) = _
  rw [mgf_gaussianReal hH, Real.coe_toNNReal _ (by positivity)]
  ring_nf
  simp [Real.exp_ne_zero]

private theorem dist_bound (x z : Boundary) : ‖x.val - z.val‖ ≤ 2 := by
  simpa [x.property, z.property] using (norm_sub_le x.val z.val).trans
    (show ‖x.val‖ + ‖z.val‖ ≤ 2 by rw [x.property, z.property]; norm_num)

private theorem radial_dist_bound (x z : Boundary) {r : ℝ} (hr : 0 ≤ r) :
    ‖x.val - z.val‖ ^ 2 ≤ 4 * ‖x.val - (r : ℂ) * z.val‖ ^ 2 := by
  have hd : ‖(r : ℂ) * z.val - z.val‖ ≤ ‖x.val - (r : ℂ) * z.val‖ := by
    have h := abs_norm_sub_norm_le x.val ((r : ℂ) * z.val)
    rw [x.property, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      z.property, mul_one] at h
    rw [← sub_one_mul, norm_mul, z.property, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h
  have htri := dist_triangle x.val ((r : ℂ) * z.val) z.val
  simp only [dist_eq_norm] at htri
  have hle : ‖x.val - z.val‖ ≤ 2 * ‖x.val - (r : ℂ) * z.val‖ := by linarith
  nlinarith [sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2 * ‖x.val - (r : ℂ) * z.val‖ by positivity) |>.mpr hle]

/-- Square-distance cost restricted to the high excursion at charge `q`. -/
def cost (q s r h : ℝ) (x z : Boundary) : ℝ :=
  if q * s < h then ‖x.val - (r : ℂ) * z.val‖ ^ 2 else 0

private theorem cost_nonneg (q s r h : ℝ) (x z : Boundary) : 0 ≤ cost q s r h x z := by
  unfold cost
  split <;> positivity

/-- A pointwise three-region estimate. Compare the low and high tails with
the chaos densities at the two endpoints, avoiding a separate tail theorem. -/
private theorem split_cost {a q s r h : ℝ} (hq : q < a) (ha : a < 2) (ha₀ : 0 ≤ a)
    (hr : 0 ≤ r) (x z : Boundary) :
    weight a s h * ‖x.val - z.val‖ ^ 2 ≤
      4 * Real.exp (-((a - q) ^ 2 / 4) * s) * weight q s h +
      4 * Real.exp (-((2 - a) ^ 2 / 4) * s) * weight 2 s h +
      4 * Real.exp ((a - a ^ 2 / 4) * s) * cost q s r h x z := by
  have h1 := cost_nonneg q s r h x z
  have h2 : ‖x.val - z.val‖ ^ 2 ≤ 4 := by
    nlinarith [dist_bound x z, norm_nonneg (x.val - z.val)]
  unfold weight
  by_cases hl : h ≤ q * s
  · have hb : Real.exp (a / 2 * h - a ^ 2 * s / 4) ≤
        Real.exp (-((a - q) ^ 2 / 4) * s) * Real.exp (q / 2 * h - q ^ 2 * s / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hl)]
    have hi := mul_le_mul hb h2 (sq_nonneg _) (by positivity)
    linarith only [hi, show 0 ≤ 4 * Real.exp (-((2 - a) ^ 2 / 4) * s) *
        Real.exp (2 / 2 * h - 2 ^ 2 * s / 4) by positivity,
        show 0 ≤ 4 * Real.exp ((a - a ^ 2 / 4) * s) * cost q s r h x z by positivity]
  by_cases hu : 2 * s ≤ h
  · have hb : Real.exp (a / 2 * h - a ^ 2 * s / 4) ≤
        Real.exp (-((2 - a) ^ 2 / 4) * s) * Real.exp (2 / 2 * h - 2 ^ 2 * s / 4) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hu)]
    have hi := mul_le_mul hb h2 (sq_nonneg _) (by positivity)
    linarith only [hi, show 0 ≤ 4 * Real.exp (-((a - q) ^ 2 / 4) * s) *
        Real.exp (q / 2 * h - q ^ 2 * s / 4) by positivity,
        show 0 ≤ 4 * Real.exp ((a - a ^ 2 / 4) * s) * cost q s r h x z by positivity]
  have hb : Real.exp (a / 2 * h - a ^ 2 * s / 4) ≤
      Real.exp ((a - a ^ 2 / 4) * s) := by
    rw [Real.exp_le_exp]
    nlinarith
  apply le_add_of_nonneg_of_le (by positivity)
  rw [cost, if_pos (lt_of_not_ge hl)]
  have hi := mul_le_mul hb (radial_dist_bound x z hr) (sq_nonneg _) (by positivity)
  linarith only [hi]

/-- Explicit bound for the expected chaos mass tested against squared distance. -/
def bound (a q s : ℝ) : ℝ :=
  4 * Real.exp (-((a - q) ^ 2 / 4) * s) + 8 * Real.exp (-((2 - a) ^ 2 / 4) * s)

theorem bound_tendsto {a q : ℝ} (hq : q < a) (ha : a < 2) :
    Tendsto (bound a q) atTop (𝓝 0) := by
  have h₁ := Real.tendsto_exp_atBot.comp
    ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg
      (show -((a - q) ^ 2 / 4) < 0 by have := sub_pos.mpr hq; exact neg_neg_of_pos (by positivity)))
  have h₂ := Real.tendsto_exp_atBot.comp
    ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg
      (show -((2 - a) ^ 2 / 4) < 0 by have := sub_pos.mpr ha; exact neg_neg_of_pos (by positivity)))
  simpa only [mul_zero, add_zero] using (h₁.const_mul 4).add (h₂.const_mul 8)

/-- We need only the one-point marginals and the mark inequality, and impose
no independence hypothesis on the point and the field. -/
theorem radial_estimate [IsProbabilityMeasure P] {a q s r : ℝ}
    (hq : q < a) (ha : a < 2) (ha₀ : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (x : Ω → Boundary) (z : Boundary) {H : Ω → ℝ} (hm : Measurable H)
    (hH : P.map H = gaussianReal 0 (2 * s).toNNReal)
    (hc : (∫⁻ ω, ENNReal.ofReal (cost q s r (H ω) (x ω) z) ∂P) ≤
      ENNReal.ofReal (Real.exp (-s))) :
    (∫⁻ ω, ENNReal.ofReal (weight a s (H ω)) *
      ENNReal.ofReal (‖(x ω).val - z.val‖ ^ 2) ∂P) ≤ ENNReal.ofReal (bound a q s) := by
  let A := 4 * Real.exp (-((a - q) ^ 2 / 4) * s)
  let B := 4 * Real.exp (-((2 - a) ^ 2 / 4) * s)
  let C := 4 * Real.exp ((a - a ^ 2 / 4) * s)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hW (t : ℝ) : Measurable (fun ω => ENNReal.ofReal (weight t s (H ω))) := by
    unfold weight
    fun_prop
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal A * ENNReal.ofReal (weight q s (H ω)) +
              ENNReal.ofReal B * ENNReal.ofReal (weight 2 s (H ω)) +
              ENNReal.ofReal C * ENNReal.ofReal (cost q s r (H ω) (x ω) z) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      have ht (t : ℝ) : 0 ≤ weight t s (H ω) := (Real.exp_pos _).le
      have hd := cost_nonneg q s r (H ω) (x ω) z
      rw [← ENNReal.ofReal_mul (ht _), ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (mul_nonneg hA (ht _)) (mul_nonneg hB (ht _)),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hA (ht _)) (mul_nonneg hB (ht _)))
          (mul_nonneg hC hd)]
      exact ENNReal.ofReal_le_ofReal (split_cost hq ha ha₀ hr _ _)
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B + ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-s)) := by
      have h1 := measurable_const (a := ENNReal.ofReal A) |>.mul (hW q)
      have h2 := measurable_const (a := ENNReal.ofReal B) |>.mul (hW 2)
      rw [lintegral_add_left (h1.add h2), lintegral_add_left h1,
        lintegral_const_mul _ (hW q), lintegral_const_mul _ (hW 2),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mean_weight hs hH,
        mean_weight hs hH, mul_one, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (zero_le _))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add hA hB,
        ← ENNReal.ofReal_add (add_nonneg hA hB) (mul_nonneg hC (Real.exp_pos _).le)]
      congr 1
      unfold A B C bound
      rw [mul_assoc 4 (Real.exp ((a - a ^ 2 / 4) * s)), ← Real.exp_add]
      ring_nf

/-- The bounded continuous test function used at the limiting mark. -/
def distanceTest (x : Boundary) : Boundary →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => ⟨‖x.val - z.val‖ ^ 2, sq_nonneg _⟩, by fun_prop⟩ 4 (by
      intro y z
      change dist (⟨‖x.val - y.val‖ ^ 2, _⟩ : ℝ≥0) ⟨‖x.val - z.val‖ ^ 2, _⟩ ≤ _
      rw [NNReal.dist_eq]
      dsimp
      rw [abs_le]
      constructor <;> nlinarith [dist_bound x y, dist_bound x z, norm_nonneg (x.val - y.val),
        norm_nonneg (x.val - z.val)])

private theorem distanceTest_coe (x z : Boundary) :
    (distanceTest x z : ℝ≥0∞) = ENNReal.ofReal (‖x.val - z.val‖ ^ 2) := by
  exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg (‖x.val - z.val‖))).symm

theorem positive_limit (x : Boundary) (μ : Measure Boundary) [μ.IsOpenPosMeasure] :
    0 < ∫⁻ z, distanceTest x z ∂μ := by
  have hm : Measurable (fun z => (distanceTest x z : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (distanceTest x).continuous).measurable
  rw [lintegral_pos_iff_support hm]
  have he : Function.support (fun z => (distanceTest x z : ℝ≥0∞)) = {x}ᶜ := by
    ext z
    simp only [Function.mem_support, distanceTest_coe, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    rw [← pos_iff_ne_zero, ENNReal.ofReal_pos, sq_pos_iff, norm_ne_zero_iff,
      sub_ne_zero, Ne, Subtype.val_injective.eq_iff, eq_comm]
  rw [he]
  apply isClosed_singleton.isOpen_compl.measure_pos μ
  let y : Boundary := ⟨-x.val, by rw [norm_neg, x.property]⟩
  refine ⟨y, ?_⟩
  change y ≠ x
  intro e
  have h : -x.val = x.val := congr_arg Subtype.val e
  have h₀ : x.val = 0 := by linear_combination -h / 2
  simpa [h₀] using x.property

/-- A mark incompatible with a full-support subcritical chaos limit cannot
exist. The measure `P` is the normalized restriction of the marked law. The
two substantive inputs are the radial one-point Gaussian laws and the
existence of an a.s. weakly convergent subsequence with full-support limit. -/
theorem marked_obstruction [IsProbabilityMeasure P] (m : Measure Boundary)
    [IsProbabilityMeasure m] {a q : ℝ} (hq : q < a) (ha : a < 2) (ha₀ : 0 ≤ a)
    (s r : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (hr : ∀ n, 0 ≤ r n)
    (hstop : Tendsto s atTop atTop)
    (H : ℕ → Ω → Boundary → ℝ) (hm : ∀ n, Measurable (Function.uncurry (H n)))
    (hH : ∀ n z, P.map (fun ω => H n ω z) = gaussianReal 0 (2 * s n).toNNReal)
    (ν : ℕ → Ω → FiniteMeasure Boundary)
    (hd : ∀ n ω, (ν n ω : Measure Boundary) = m.withDensity
      (fun z => ENNReal.ofReal (weight a (s n) (H n ω z))))
    (μ : Ω → FiniteMeasure Boundary)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ν n ω) atTop (𝓝 (μ ω)))
    (hfull : ∀ᵐ ω ∂P, (μ ω : Measure Boundary).IsOpenPosMeasure)
    (x : Ω → Boundary) (hx : Measurable x)
    (hc : ∀ n z, (∫⁻ ω, ENNReal.ofReal (cost q (s n) (r n) (H n ω z) (x ω) z) ∂P) ≤
      ENNReal.ofReal (Real.exp (-(s n)))) :
    False := by
  let g (n : ℕ) (ω : Ω) (z : Boundary) :=
    ENNReal.ofReal (weight a (s n) (H n ω z)) * ENNReal.ofReal (‖(x ω).val - z.val‖ ^ 2)
  have hg (n : ℕ) : Measurable (Function.uncurry (g n)) := by
    have hH' : Measurable (fun p : Ω × Boundary => H n p.1 p.2) := hm n
    unfold Function.uncurry g weight
    fun_prop
  let G (n : ℕ) (ω : Ω) := ∫⁻ z, g n ω z ∂m
  have hG (n : ℕ) : Measurable (G n) := (hg n).lintegral_prod_right
  have he (n : ℕ) : (∫⁻ ω, G n ω ∂P) ≤ ENNReal.ofReal (bound a q (s n)) := by
    unfold G
    rw [lintegral_lintegral_swap (hg n).aemeasurable]
    calc
      _ ≤ ∫⁻ _z, ENNReal.ofReal (bound a q (s n)) ∂m := by
        apply lintegral_mono
        intro z
        exact radial_estimate hq ha ha₀ (hr n) (hs n) x z
          ((hm n).comp (measurable_id.prodMk measurable_const)) (hH n z) (hc n z)
      _ = _ := by simp
  have h0 : (∫⁻ ω, liminf (fun n => G n ω) atTop ∂P) = 0 := by
    have hl := ENNReal.tendsto_ofReal ((bound_tendsto hq ha).comp hstop)
    rw [ENNReal.ofReal_zero] at hl
    exact le_antisymm ((lintegral_liminf_le hG).trans
      ((liminf_le_liminf (Eventually.of_forall he)).trans hl.liminf_eq.le)) bot_le
  obtain ⟨ω, hω, ht, hμ⟩ := (((lintegral_eq_zero_iff (Measurable.liminf hG)).mp h0).and
    (hlim.and hfull)).exists
  letI : (μ ω : Measure Boundary).IsOpenPosMeasure := hμ
  have heq (n : ℕ) : G n ω = ∫⁻ z, distanceTest (x ω) z ∂(ν n ω : Measure Boundary) := by
    have hH' : Measurable (H n ω) := (hm n).comp (measurable_const.prodMk measurable_id)
    have hw : Measurable (fun z => ENNReal.ofReal (weight a (s n) (H n ω z))) := by
      unfold weight
      fun_prop
    have ht' : Measurable (fun z => (distanceTest (x ω) z : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp (distanceTest (x ω)).continuous).measurable
    rw [hd, lintegral_withDensity_eq_lintegral_mul m hw ht']
    unfold G g
    simp only [Pi.mul_apply, distanceTest_coe]
  change liminf (fun n => G n ω) atTop = 0 at hω
  simp_rw [heq] at hω
  rw [(FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp ht (distanceTest (x ω))).liminf_eq] at hω
  exact (positive_limit (x ω) (μ ω : Measure Boundary)).ne' hω

open scoped ComplexConjugate

/-- The mark has a rotation-invariant distribution under the restricted law. -/
def RotationInvariant (P : Measure Ω) (x : Ω → Boundary) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → P.map (fun ω => u * (x ω).val) = P.map (fun ω => (x ω).val)

theorem power_mean_zero {x : Ω → Boundary} (hx : Measurable x)
    (hrot : RotationInvariant P x) (n : ℕ) :
    (∫ ω, (x ω).val ^ (n + 1) ∂P) = 0 := by
  let u := Complex.exp (↑(Real.pi / ((n : ℝ) + 1)) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : u ^ (n + 1) = -1 := by
    unfold u
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), Complex.exp_pi_mul_I]
  have he := congr_arg (fun μ : Measure ℂ => ∫ z, z ^ (n + 1) ∂μ) (hrot u hu)
  dsimp only at he
  have hm : Measurable (fun ω => (x ω).val) := measurable_subtype_coe.comp hx
  have ht : Measurable (fun z : ℂ => z ^ (n + 1)) := by fun_prop
  rw [integral_map (measurable_const.mul hm).aemeasurable ht.aestronglyMeasurable,
    integral_map hm.aemeasurable ht.aestronglyMeasurable] at he
  simp only [mul_pow, hp, integral_const_mul] at he
  linear_combination -he / 2

/-- Automorphism carrying the origin to `u`. -/
def diskMap (u z : ℂ) := (z + u) / (1 + conj u * z)

private theorem denom_ne {u : ℂ} (hu : ‖u‖ < 1) (z : Boundary) :
    1 + conj u * z.val ≠ 0 := by
  intro he
  have h : conj u * z.val = -1 := by linear_combination he
  have h' := congr_arg norm h
  rw [norm_mul, Complex.norm_conj, z.property, mul_one, norm_neg, norm_one] at h'
  exact hu.ne h'

theorem norm_diskMap {u : ℂ} (hu : ‖u‖ < 1) (z : Boundary) : ‖diskMap u z.val‖ = 1 := by
  rw [diskMap, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (denom_ne hu z)), one_mul]
  have h : ‖z.val + u‖ ^ 2 = ‖1 + conj u * z.val‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_add, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_one,
      Complex.normSq_eq_norm_sq z.val, z.property, one_mul, Complex.conj_re, mul_comm z.val]
    ring
  nlinarith [norm_nonneg (z.val + u), norm_nonneg (1 + conj u * z.val)]

set_option maxHeartbeats 800000 in
/-- Mean value property on the circle, proved by the uniformly summable
geometric expansion of the disk automorphism. -/
theorem diskMap_mean [IsProbabilityMeasure P] {x : Ω → Boundary} (hx : Measurable x)
    (hrot : RotationInvariant P x) {u : ℂ} (hu : ‖u‖ < 1) :
    (∫ ω, diskMap u (x ω).val ∂P) = u := by
  let F (n : ℕ) (ω : Ω) := (-conj u) ^ n * (x ω).val ^ (n + 1)
  have hnorm (n : ℕ) (ω : Ω) : ‖F n ω‖ = ‖u‖ ^ n := by
    simp only [F, norm_mul, norm_pow, norm_neg, Complex.norm_conj, (x ω).property, one_pow, mul_one]
  have hi (n : ℕ) : Integrable (F n) P := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold F; fun_prop) (‖u‖ ^ n) (ae_of_all _ ?_)
    exact fun ω => (hnorm n ω).le
  have hs : Summable (fun n => ∫ ω, ‖F n ω‖ ∂P) := by
    simpa [hnorm] using hu
  have hsum : (∫ ω, ∑' n, F n ω ∂P) = 0 := by
    rw [← integral_tsum_of_summable_integral_norm hi hs]
    simp only [F, integral_const_mul, power_mean_zero hx hrot, mul_zero, tsum_zero]
  have he (ω : Ω) : diskMap u (x ω).val - u = (1 - u * conj u) * ∑' n, F n ω := by
    have hlt : ‖-conj u * (x ω).val‖ < 1 := by
      rwa [norm_mul, norm_neg, Complex.norm_conj, (x ω).property, mul_one]
    have hp := ((hasSum_geometric_of_norm_lt_one hlt).mul_right (x ω).val).tsum_eq
    have ht : (∑' n, F n ω) = (1 + conj u * (x ω).val)⁻¹ * (x ω).val := by
      simp only [mul_pow, mul_assoc, ← pow_succ] at hp
      rw [neg_mul, sub_neg_eq_add] at hp
      exact hp
    rw [ht, diskMap, div_eq_mul_inv]
    linear_combination u * (mul_inv_cancel₀ (denom_ne hu (x ω)))
  have hi' : Integrable (fun ω => diskMap u (x ω).val) P :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold diskMap; fun_prop) 1
      (ae_of_all _ fun ω => (norm_diskMap hu (x ω)).le)
  apply sub_eq_zero.mp
  have hc : (∫ _ω, u ∂P) = u := by simp
  conv_lhs => rhs; rw [← hc]
  rw [← integral_sub hi' (integrable_const _)]
  simp_rw [he, integral_const_mul, hsum, mul_zero]

theorem diskMap_second_moment [IsProbabilityMeasure P] {x : Ω → Boundary}
    (hx : Measurable x) (hrot : RotationInvariant P x) {u : ℂ} (hu : ‖u‖ < 1) :
    (∫⁻ ω, ENNReal.ofReal (‖diskMap u (x ω).val - u‖ ^ 2) ∂P) =
      ENNReal.ofReal (1 - ‖u‖ ^ 2) := by
  let f (ω : Ω) := diskMap u (x ω).val
  have hi : Integrable f P :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold f diskMap; fun_prop) 1
      (ae_of_all _ fun ω => (norm_diskMap hu (x ω)).le)
  have hm : (∫ ω, f ω ∂P) = u := diskMap_mean hx hrot hu
  have he (ω : Ω) : ‖diskMap u (x ω).val - u‖ ^ 2 =
      1 + ‖u‖ ^ 2 - 2 * RCLike.re (f ω * conj u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, norm_diskMap hu, Complex.normSq_eq_norm_sq, one_pow]
    rfl
  have hir : Integrable (fun ω => RCLike.re (f ω * conj u)) P := (hi.mul_const _).re
  have hsq : Integrable (fun ω => ‖diskMap u (x ω).val - u‖ ^ 2) P := by
    simp_rw [he]
    exact (integrable_const _).sub (hir.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (hir.const_mul _), integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, integral_re (hi.mul_const _), integral_mul_const,
    hm, Complex.mul_conj]
  change ENNReal.ofReal (1 + ‖u‖ ^ 2 - 2 * (Complex.ofReal (Complex.normSq u)).re) = _
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  congr 1
  ring

/-- The high-excursion estimate (equation `eq:mark-bound`). Here `T` acts
on the field and on the mark by the inverse disk automorphism. The sign
condition is applied to the transformed additive constant before restriction. -/
theorem mark_bound [IsProbabilityMeasure P] {x : Ω → Boundary} (hx : Measurable x)
    (hrot : RotationInvariant P x) (J : Measure Ω) (k : ℝ≥0∞)
    (c : Ω → ℝ) (hc : Measurable c) (hP : P = k • J.restrict {ω | 0 < c ω})
    {q s r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hr' : r < 1)
    (hs : 1 - r ^ 2 = Real.exp (-s))
    (H : Ω → ℝ) (z : Boundary)
    (T : Ω → Ω) (ht : MeasurePreserving T J J)
    (hT : ∀ᵐ ω ∂J, c (T ω) = c ω + H ω / q - s)
    (hX : ∀ᵐ ω ∂J, diskMap (↑r * z.val) (x (T ω)).val = (x ω).val) :
    (∫⁻ ω, ENNReal.ofReal (cost q s r (H ω) (x ω) z) ∂P) ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  let A := {ω | 0 < c ω}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hc
  let u : ℂ := ↑r * z.val
  have hu : ‖u‖ = r := by
    rw [show u = (r : ℂ) * z.val from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, z.property, mul_one]
  let g (ω : Ω) := ENNReal.ofReal (‖diskMap u (x ω).val - u‖ ^ 2)
  have hg : Measurable g := by unfold g diskMap; fun_prop
  have he : (∫⁻ ω, g ω ∂P) = ENNReal.ofReal (Real.exp (-s)) := by
    unfold g
    rw [diskMap_second_moment hx hrot (hu.trans_lt hr'), hu, hs]
  rw [← he, hP, lintegral_smul_measure, lintegral_smul_measure]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  rw [← lintegral_indicator hm, ← lintegral_indicator hm, ← ht.lintegral_comp (hg.indicator hm)]
  apply lintegral_mono_ae
  filter_upwards [hT, hX] with ω h1 h2
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem h]
    by_cases hy : q * s < H ω
    · have hpos : s < H ω / q := (lt_div_iff₀ hq).mpr (by rwa [mul_comm])
      have hA : T ω ∈ A := by
        change 0 < c (T ω)
        change 0 < c ω at h
        linarith
      rw [Set.indicator_of_mem hA, cost, if_pos hy]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal (‖diskMap u (x (T ω)).val - u‖ ^ 2)
      change diskMap u (x (T ω)).val = _ at h2
      rw [h2]
    · rw [cost, if_neg hy, ENNReal.ofReal_zero]
      exact bot_le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

/-- Rotations preserve the conditioning event, so the mark is uniform even
though the restriction may leave it highly dependent on the field. -/
theorem rotation_restrict {x : Ω → Boundary} (hx : Measurable x)
    (J : Measure Ω) (k : ℝ≥0∞) (c : Ω → ℝ) (hc : Measurable c)
    (hP : P = k • J.restrict {ω | 0 < c ω})
    (hrot : ∀ u : ℂ, ‖u‖ = 1 → ∃ T : Ω → Ω, MeasurePreserving T J J ∧
      (∀ᵐ ω ∂J, c (T ω) = c ω) ∧ (∀ᵐ ω ∂J, (x (T ω)).val = u * (x ω).val)) :
    RotationInvariant P x := by
  intro u hu
  obtain ⟨T, ht, htc, htx⟩ := hrot u hu
  let A := {ω | 0 < c ω}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hc
  have he : T ⁻¹' A =ᵐ[J] A := by
    filter_upwards [htc] with ω h
    change (0 < c (T ω)) = (0 < c ω)
    rw [h]
  have hT := (ht.restrict_preimage hm).map_eq
  rw [Measure.restrict_congr_set he] at hT
  have hxm : Measurable (fun ω => (x ω).val) := measurable_subtype_coe.comp hx
  rw [hP, Measure.map_smul, Measure.map_smul]
  congr 1
  calc
    _ = (J.restrict A).map ((fun ω => (x ω).val) ∘ T) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_of_ae htx] with ω h using h.symm
    _ = _ := by rw [← Measure.map_map hxm ht.measurable, hT]

/-- The radial scales used for the circle chaos at a subcritical exponent.
The use of a subsequence is enough, since the convergence in probability
from the circle chaos theorem yields such a sequence. -/
def FullSupportChaos (P : Measure Ω) (m : Measure Boundary) (H : ℝ → Ω → Boundary → ℝ)
    (a : ℝ) : Prop :=
  ∃ (s r : ℕ → ℝ) (ν : ℕ → Ω → FiniteMeasure Boundary) (μ : Ω → FiniteMeasure Boundary),
    Tendsto s atTop atTop ∧
    (∀ n, 0 ≤ s n ∧ 0 < r n ∧ r n < 1 ∧ 1 - r n ^ 2 = Real.exp (-(s n))) ∧
    (∀ n ω, (ν n ω : Measure Boundary) = m.withDensity
      (fun z => ENNReal.ofReal (weight a (s n) (H (r n) ω z)))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ν n ω) atTop (𝓝 (μ ω))) ∧
    (∀ᵐ ω ∂P, (μ ω : Measure Boundary).IsOpenPosMeasure)

/-- Necessity in `thm:uniform`. The rotations and translations are lifted to the
space carrying the marked law `J`. The hypotheses on their action specify only
the additive constant and the mark. `P` is the normalized restriction to a
positive additive constant. Besides those transformation rules, the
field-specific inputs are Gaussian one-point marginals under `P` and
the full-support radial chaos limit at each strictly subcritical exponent. -/
theorem boundary_charge_ge_two [IsProbabilityMeasure P]
    (m : Measure Boundary) [IsProbabilityMeasure m]
    (x : Ω → Boundary) (hx : Measurable x)
    (J : Measure Ω) (k : ℝ≥0∞) (c : Ω → ℝ) (hc : Measurable c)
    (hP : P = k • J.restrict {ω | 0 < c ω}) {q : ℝ} (hq : 0 < q)
    (H : ℝ → Ω → Boundary → ℝ)
    (hm : ∀ r, 0 < r → r < 1 → Measurable (Function.uncurry (H r)))
    (hG : ∀ r s, 0 < r → r < 1 → 1 - r ^ 2 = Real.exp (-s) → ∀ z,
      P.map (fun ω => H r ω z) = gaussianReal 0 (2 * s).toNNReal)
    (hchaos : ∀ a, 0 < a → a < 2 → FullSupportChaos P m H a)
    (hrot : ∀ u : ℂ, ‖u‖ = 1 → ∃ T : Ω → Ω, MeasurePreserving T J J ∧
      (∀ᵐ ω ∂J, c (T ω) = c ω) ∧ (∀ᵐ ω ∂J, (x (T ω)).val = u * (x ω).val))
    (hact : ∀ r s, 0 < r → r < 1 → 1 - r ^ 2 = Real.exp (-s) → ∀ z : Boundary,
      ∃ T : Ω → Ω, MeasurePreserving T J J ∧
        (∀ᵐ ω ∂J, c (T ω) = c ω + H r ω z / q - s) ∧
        (∀ᵐ ω ∂J, diskMap (↑r * z.val) (x (T ω)).val = (x ω).val)) :
    2 ≤ q := by
  by_contra! hq'
  obtain ⟨a, hqa, ha⟩ := exists_between hq'
  have ha₀ := hq.trans hqa
  obtain ⟨s, r, ν, μ, hstop, hs, hd, hlim, hfull⟩ := hchaos a ha₀ ha
  apply marked_obstruction m hqa ha ha₀.le s r (fun n => (hs n).1)
    (fun n => (hs n).2.1.le) hstop (fun n => H (r n))
    (fun n => hm _ (hs n).2.1 (hs n).2.2.1)
    (fun n => hG _ _ (hs n).2.1 (hs n).2.2.1 (hs n).2.2.2)
    ν hd μ hlim hfull x hx
  intro n z
  obtain ⟨_, hr, hr', hsr⟩ := hs n
  obtain ⟨T, ht, htc, htx⟩ := hact _ _ hr hr' hsr z
  exact mark_bound hx (rotation_restrict hx J k c hc hP hrot) J k c hc hP hq hr.le hr' hsr
    (fun ω => H (r n) ω z) z T ht htc htx

end
end DiskDet.UniformEmbedding
