import DiskDet.ModeChange

/-! # From a translation identity to the perimeter correction

Here R(ω,u) is the r-th power of the perimeter after adding u to the
sampled disk. The translation law is an input. Integrating out the
translation parameter proves the density formula in Appendix C, including
the assertion that this version is everywhere finite and positive under
a uniform bound on perimeter ratios. No bound on random original modes
is required.
-/
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace DiskDet.ModeChange
variable {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}

abbrev Vec (K : ℕ) := Fin K → ℝ

/-- Measurable translation of disks and the change of measure it induces.
The positive p is the Lebesgue density of the shifted reference Gaussian,
and w extracts the harmonic modes. -/
structure Translation (P : Measure Ω) (K : ℕ) where
  w : Ω → Vec K
  p : Vec K → ℝ≥0∞
  R : Ω × Vec K → ℝ≥0∞
  T : Vec K → Ω → Ω
  mw : Measurable w
  mp : Measurable p
  mR : Measurable R
  mT : ∀ u, Measurable (T u)
  pos : ∀ v, p v ≠ 0
  fin : ∀ v, p v ≠ ⊤
  mass : ∫⁻ v, p v = 1
  shift : ∀ u ω, w (T u ω) = w ω + u
  translate : ∀ u, P.map (T u) = P.withDensity
    (fun ω => p (w ω - u) / p (w ω) * R (ω, -u))

namespace Translation
variable {P : Measure Ω} (d : Translation P K)

/-- Equation (z-translate), prior to passing from extended to ordinary reals. -/
def Z (v : Vec K) : ℝ≥0∞ := ∫⁻ ω, d.R (ω, v - d.w ω) ∂P

theorem measurable_Z [SFinite P] : Measurable d.Z := by
  have hw := d.mw
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  apply d.mR.comp
  fun_prop

/-- Test the shifted law against p(w) f(w-u). -/
theorem test_shift {f : Vec K → ℝ≥0∞} (hf : Measurable f) (u : Vec K) :
    (∫⁻ ω, d.p (d.w ω + u) * f (d.w ω) ∂P) =
      ∫⁻ ω, d.p (d.w ω - u) * f (d.w ω - u) * d.R (ω, -u) ∂P := by
  have hw := d.mw
  have hp := d.mp
  have hR := d.mR
  let g := fun ω => d.p (d.w ω) * f (d.w ω - u)
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ = ∫⁻ ω, g ω ∂P.map (d.T u) := by
      rw [lintegral_map hg (d.mT u)]
      simp only [g, d.shift, add_sub_cancel_right]
    _ = _ := by
      rw [d.translate, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
      apply lintegral_congr
      intro ω
      simp only [Pi.mul_apply, g]
      rw [mul_mul_mul_comm, mul_comm (d.p (d.w ω - u) / _),
        ENNReal.mul_div_cancel (d.pos _) (d.fin _), mul_comm (d.R _), mul_assoc]

/-- Integrating over all u identifies the law with density p(v) Z(v). -/
theorem test_density [SFinite P] {f : Vec K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (d.w ω) ∂P) = ∫⁻ v, d.p v * f v * d.Z v := by
  have hw := d.mw
  have hp := d.mp
  have hR := d.mR
  calc
    _ = ∫⁻ ω, ∫⁻ u, d.p (d.w ω + u) * f (d.w ω) ∂volume ∂P := by
      apply lintegral_congr
      intro ω
      rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left_eq_self d.p,
        d.mass, one_mul]
    _ = ∫⁻ u, ∫⁻ ω, d.p (d.w ω - u) * f (d.w ω - u) * d.R (ω, -u) ∂P ∂volume := by
      rw [lintegral_lintegral_swap]
      · apply lintegral_congr
        exact d.test_shift hf
      · exact Measurable.aemeasurable (by unfold Function.uncurry; fun_prop)
    _ = ∫⁻ ω, ∫⁻ v, d.p v * f v * d.R (ω, v - d.w ω) ∂volume ∂P := by
      rw [lintegral_lintegral_swap]
      · apply lintegral_congr
        intro ω
        rw [← lintegral_sub_left_eq_self (fun v => d.p v * f v * d.R (ω, v - d.w ω)) (d.w ω)]
        simp only [sub_right_comm (d.w ω) _ (d.w ω), sub_self, zero_sub]
      · exact Measurable.aemeasurable (by unfold Function.uncurry; fun_prop)
    _ = _ := by
      rw [lintegral_lintegral_swap]
      · apply lintegral_congr
        intro v
        exact lintegral_const_mul _ (by fun_prop)
      · exact Measurable.aemeasurable (by unfold Function.uncurry; fun_prop)

theorem density [SFinite P] :
    P.map d.w = ((volume : Measure (Vec K)).withDensity d.p).withDensity d.Z := by
  ext s hs
  rw [← withDensity_mul _ d.mp d.measurable_Z, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) d.mw,
    d.test_density (measurable_one.indicator hs)]
  apply lintegral_congr
  intro v
  by_cases h : v ∈ s <;> simp [h]

/-- A deterministic cost bounding the logarithm of the change in R.
For harmonic translations use cost u = |r| s ‖u‖∞ on the circle. -/
def Controlled (cost : Vec K → ℝ) : Prop :=
  ∀ ω x u, d.R (ω, x + u) ≤ ENNReal.ofReal (Real.exp (cost u)) * d.R (ω, x)

theorem Z_bound {cost : Vec K → ℝ} (h : d.Controlled cost) (v u : Vec K) :
    d.Z (v + u) ≤ ENNReal.ofReal (Real.exp (cost u)) * d.Z v := by
  unfold Z
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  simp only [add_sub_right_comm v u]
  exact h _ _ _

variable [IsProbabilityMeasure P]

theorem mass_one : ∫⁻ v, d.p v * d.Z v = 1 := by
  simpa using (d.test_density (f := fun _ => 1) measurable_const).symm

theorem Z_finite {cost : Vec K → ℝ} (h : d.Controlled cost) (v : Vec K) :
    d.Z v < ⊤ := by
  obtain ⟨w, hw⟩ := (ae_lt_top (d.mp.mul d.measurable_Z)
    (by rw [d.mass_one]; exact ENNReal.one_ne_top)).exists
  have hf := ENNReal.lt_top_of_mul_ne_top_right hw.ne (d.pos w)
  have hb := d.Z_bound h w (v - w)
  rw [add_sub_cancel] at hb
  exact lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

theorem Z_positive {cost : Vec K → ℝ} (h : d.Controlled cost) (v : Vec K) :
    0 < d.Z v := by
  by_contra! hn
  have hz : ∀ w, d.Z w = 0 := by
    intro w
    have hb := d.Z_bound h v (w - v)
    rw [add_sub_cancel, nonpos_iff_eq_zero.mp hn, mul_zero] at hb
    exact nonpos_iff_eq_zero.mp hb
  have hm := d.mass_one
  simp [hz] at hm

def correction (v : Vec K) : ℝ := (d.Z v).toReal

theorem measurable_correction : Measurable d.correction := d.measurable_Z.ennreal_toReal

theorem correction_pos {cost : Vec K → ℝ} (h : d.Controlled cost) (v : Vec K) :
    0 < d.correction v :=
  ENNReal.toReal_pos (d.Z_positive h v).ne' (d.Z_finite h v).ne

theorem log_bound {cost : Vec K → ℝ} (h : d.Controlled cost) (v u : Vec K) :
    Real.log (d.correction (v + u)) - Real.log (d.correction v) ≤ cost u := by
  have hc := d.correction_pos h
  have hb := (ENNReal.toReal_le_toReal (d.Z_finite h _).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.Z_finite h v).ne)).mpr (d.Z_bound h v u)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hb
  rw [sub_le_iff_le_add, ← Real.log_exp (cost u), ← Real.log_mul (Real.exp_pos _).ne' (hc v).ne']
  exact Real.log_le_log (hc _) hb

theorem log_bias {cost : Vec K → ℝ} (h : d.Controlled cost) (hs : ∀ u, cost (-u) = cost u)
    (v u : Vec K) :
    |Real.log (d.correction (v + u)) - Real.log (d.correction v)| ≤ cost u := by
  have hm := d.log_bound h (v + u) (-u)
  rw [add_neg_cancel_right, hs] at hm
  exact abs_sub_le_iff.mpr ⟨d.log_bound h v u, hm⟩

section Perimeter
variable {B : Type*} [MeasurableSpace B]

/-- Bounding the translated perimeter above and below requires only
a pointwise bound on the perturbation on the circle. -/
theorem perimeter_bound (ν : Measure B) [IsProbabilityMeasure ν]
    {f g : B → ℝ} {A r : ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ m : ℝ, ∀ z, f z ≤ m) (bg : ∃ m : ℝ, ∀ z, g z ≤ m)
    (h : ∀ z, |g z - f z| ≤ A) :
    ENNReal.ofReal ((∫ z, Real.exp (g z) ∂ν) ^ r) ≤
      ENNReal.ofReal (Real.exp (|r| * A)) *
      ENNReal.ofReal ((∫ z, Real.exp (f z) ∂ν) ^ r) := by
  have hi {k : B → ℝ} (hk : Measurable k) (bk : ∃ m : ℝ, ∀ z, k z ≤ m) :
      Integrable (fun z => Real.exp (k z)) ν := by
    obtain ⟨m, hm⟩ := bk
    apply (integrable_const (Real.exp m)).mono' hk.exp.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (hm z)
  have ip {k : B → ℝ} (hk : Integrable (fun z => Real.exp (k z)) ν) :
      0 < ∫ z, Real.exp (k z) ∂ν := by
    have hs : Function.support (fun z => Real.exp (k z)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hk, hs, measure_univ]
    norm_num
  have ih {u v : B → ℝ} (hu : Integrable (fun z => Real.exp (u z)) ν)
      (hv : Integrable (fun z => Real.exp (v z)) ν) (hb : ∀ z, u z - v z ≤ A) :
      Real.log (∫ z, Real.exp (u z) ∂ν) - Real.log (∫ z, Real.exp (v z) ∂ν) ≤ A := by
    rw [sub_le_iff_le_add, ← Real.log_exp A,
      ← Real.log_mul (Real.exp_pos _).ne' (ip hv).ne', ← integral_const_mul]
    apply Real.log_le_log (ip hu)
    apply integral_mono hu (hv.const_mul _)
    intro z
    simp only [← Real.exp_add, Real.exp_le_exp]
    exact sub_le_iff_le_add.mp (hb z)
  have i₁ := hi hf bf
  have i₂ := hi hg bg
  have hm := abs_sub_le_iff.mpr ⟨ih i₂ i₁ (fun z => (abs_sub_le_iff.mp (h z)).1),
    ih i₁ i₂ (fun z => (abs_sub_le_iff.mp (h z)).2)⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (ip i₂) _)
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (ip i₁) _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (ip i₁) _).ne',
    Real.log_exp, Real.log_rpow (ip i₁), Real.log_rpow (ip i₂),
    ← sub_le_iff_le_add, ← mul_sub]
  exact le_trans (le_abs_self _) ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left hm (abs_nonneg _)))

omit [IsProbabilityMeasure P] in
/-- The cost appearing in the paper for the correction, valid for all r,
including the negative exponent -1 at the critical boundary. -/
theorem controlled_perimeter {s r : ℝ} (hs : 0 ≤ s) (ν : Ω → Measure B)
    [∀ ω, IsProbabilityMeasure (ν ω)] (eval : Vec K → B → ℝ) (bound : Vec K → ℝ)
    (hm : ∀ x, Measurable (eval x)) (ha : ∀ x u z, eval (x + u) z = eval x z + eval u z)
    (hb : ∀ x z, |eval x z| ≤ bound x)
    (hR : ∀ ω x, d.R (ω, x) = ENNReal.ofReal ((∫ z, Real.exp (s * eval x z) ∂ν ω) ^ r)) :
    d.Controlled (fun u => |r| * (s * bound u)) := by
  have b (x : Vec K) : ∃ m : ℝ, ∀ z, s * eval x z ≤ m :=
    ⟨s * bound x, fun z => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x z)) hs⟩
  intro ω x u
  rw [hR, hR]
  apply perimeter_bound (ν ω) (measurable_const.mul (hm _)) (measurable_const.mul (hm _))
    (b x) (b (x + u))
  intro z
  simp only [ha, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (hb u z) hs
end Perimeter

open ProbabilityTheory Gaussian

/-- The shifted Gaussian reference distribution, expressed as a density. -/
def gaussianDensity (a : Charges) (v : Vec K) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal (center a.r a.β i) (variance a.r) (v i))

theorem gaussianDensity_law (a : Charges) :
    (volume : Measure (Vec K)).withDensity (gaussianDensity a) =
      modes a.r (center a.r a.β) :=
  (pi_pdf a.hr _).symm

variable {N : ℕ}

/-- Recover the joint marginal law from the translation identity, an
independent bulk and the deterministic bound for perimeter changes. -/
theorem joint_law (a : Charges) (hd : d.p = gaussianDensity a)
    {cost : Vec K → ℝ} (hc : d.Controlled cost)
    {bulk : Ω → Vec N} (hm : Measurable bulk) (hb : P.map bulk = modes a.q 0)
    (hi : IndepFun bulk d.w P) :
    P.map (fun ω => (bulk ω, d.w ω)) = law a N d.correction := by
  letI : IsProbabilityMeasure (modes a.r (center a.r a.β : Vec K)) := by
    unfold modes; infer_instance
  have hZ : (fun x => ENNReal.ofReal (d.correction x)) = d.Z :=
    funext fun x => ENNReal.ofReal_toReal (d.Z_finite hc x).ne
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable d.mw.aemeasurable).mp hi,
    hb, d.density, hd, gaussianDensity_law, ← hZ,
    prod_withDensity_right d.measurable_correction.ennreal_ofReal]
  rfl

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Composition of the Appendix C density argument with the exact finite
transfer. The two translation laws and independent Gaussian bulk projections
are inputs. No prior density for either observed harmonic projection, tail
moment hypothesis or common sample space is required. -/
theorem transfer (e : Translation P' K) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (a b : Charges) (hd : d.p = gaussianDensity a) (he : e.p = gaussianDensity b)
    {cost₀ cost₁ : Vec K → ℝ} (hc : d.Controlled cost₀) (hc' : e.Controlled cost₁)
    {x : Ω → Vec N} {y : Ω' → Vec N} (hx : Measurable x) (hy : Measurable y)
    (hxg : P.map x = modes a.q 0) (hyg : P'.map y = modes b.q 0)
    (hxi : IndepFun x d.w P) (hyi : IndepFun y e.w P') :
    let X := fun ω => (x ω, d.w ω)
    let Y := fun ω => (y ω, e.w ω)
    let F := fun ω => ENNReal.ofReal (weight ζ a b d.correction e.correction (X ω))
    (∫⁻ ω, F ω ∂P) = (ENNReal.ofReal (factor a b N K))⁻¹ ∧
    0 < (∫⁻ ω, F ω ∂P) ∧ (∫⁻ ω, F ω ∂P) < ⊤ ∧
    IsProbabilityMeasure (P.withDensity (Boundary.normalize P F)) ∧
    (P.withDensity (Boundary.normalize P F)).map X = P'.map Y :=
  mode_change hζ a b d.measurable_correction e.measurable_correction (d.correction_pos hc)
    (hx.prodMk d.mw) (hy.prodMk e.mw)
    (d.joint_law a hd hc hx hxg hxi) (e.joint_law b he hc' hy hyg hyi)

end Translation
end DiskDet.ModeChange
