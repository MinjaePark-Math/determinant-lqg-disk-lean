import DiskDet.HarmonicKernel
import DiskDet.LiouvilleField

/-!
# Half-plane to disk normalization (Lemma B.1)

The unscaled half-plane zero mode has density exp(-Q s). After dividing
by Q, the Jacobian is Q and the density is exp(-Q² t). The random translation
of t by the field average tilts the centered field. The last step uses
the Gaussian translation law and the covariance identities of the paper.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace DiskDet.HalfPlane
open TwoCharge
noncomputable section

/-- Lebesgue Jacobian of the zero-mode scaling. -/
theorem volume_div {q : ℝ} (hq : 0 < q) :
    (volume : Measure ℝ).map (fun s => s / q) = ENNReal.ofReal q • volume := by
  simp_rw [div_eq_mul_inv]
  rw [Real.map_volume_mul_right (inv_ne_zero hq.ne'), inv_inv, abs_of_pos hq]

/-- The change of precision with the Jacobian retained in the infinite measure. -/
theorem constant_scale {q : ℝ} (hq : 0 < q) :
    (FullField.constantMeasure q).map (fun s => s / q) =
      ENNReal.ofReal q • constantLaw q := by
  let f := fun t : ℝ => ENNReal.ofReal (Real.exp (-(q^2)*t))
  have he : f ∘ (fun s : ℝ => s / q) = fun s => ENNReal.ofReal (Real.exp (-q*s)) := by
    funext s
    simp only [Function.comp_apply, f]
    congr 2
    field_simp
  have h := SequenceLaw.map_density_comp volume
    (show Measurable (fun s : ℝ => s / q) by fun_prop)
    (show Measurable f by unfold f; fun_prop)
  rw [volume_div hq, withDensity_smul_measure, he] at h
  exact h.symm

def tilt (q V y : ℝ) := ENNReal.ofReal (Real.exp (q*y - q^2*V/2))

/-- Here y is the realized boundary average of the pulled-back field, r the
boundary average of the deterministic correction, and V the former's variance. -/
theorem constant_affine {q V r : ℝ} (hq : 0 < q) (hV : V = -2*r) (y : ℝ) :
    (FullField.constantMeasure q).map (fun s => (s + y)/q + r) =
      ENNReal.ofReal q • (tilt q V y • constantLaw q) := by
  have he : (fun s : ℝ => (s+y)/q + r) =
      (fun u => u - (-y)/q - V/2) ∘ (fun s => s/q) := by
    funext s
    simp only [Function.comp_apply, hV, add_div]
    ring
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), constant_scale hq,
    Measure.map_smul, HarmonicKernel.translate_constant hq]
  simp only [tilt, neg_mul_neg]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Change variables conditionally at every value of the Gaussian sample.
The transformed constant and the tilted sample have a product law. -/
theorem joint_change (μ : Measure Ω) {q V r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    {Y : Ω → ℝ} (hY : Measurable Y) :
    (μ.prod (FullField.constantMeasure q)).map
      (fun z : Ω × ℝ => (z.1, (z.2 + Y z.1)/q + r)) =
      ENNReal.ofReal q • ((μ.withDensity (tilt q V ∘ Y)).prod (constantLaw q)) := by
  letI : SFinite (constantLaw q) := by unfold constantLaw; infer_instance
  let T := fun z : Ω × ℝ => (z.1, (z.2 + Y z.1)/q + r)
  have hm : Measurable T := by unfold T; fun_prop
  have hf : Measurable (tilt q V ∘ Y) := by unfold tilt; fun_prop
  ext s hs
  have hg : Measurable (fun x : Ω => constantLaw q (Prod.mk x ⁻¹' s)) :=
    measurable_measure_prodMk_left hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.smul_apply, smul_eq_mul,
    Measure.prod_apply hs, lintegral_withDensity_eq_lintegral_mul μ hf hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (hf.mul hg)]
  apply lintegral_congr
  intro x
  have he := congrArg (fun ν : Measure ℝ => ν (Prod.mk x ⁻¹' s))
    (constant_affine hq hV (Y x))
  dsimp only at he
  rw [Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul] at he
  exact he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]

/-- Normalization after the Gaussian tilt. Here X and R denote respectively
the centered random and deterministic pulled-back fields, Y and r their
boundary averages, and c the field identically equal to one. -/
theorem normalization_of_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q V r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    {Y : Ω → ℝ} (hY : Measurable Y) {X : Ω → E} (hX : Measurable X)
    (R c : E) (hshift : (μ.withDensity (tilt q V ∘ Y)).map (fun ω => X ω + q • R) = μ.map X) :
    (μ.prod (FullField.constantMeasure q)).map (fun z : Ω × ℝ =>
      q⁻¹ • (X z.1 + Y z.1 • c + z.2 • c) + (R + r • c)) =
      ENNReal.ofReal q • FullField.law (q^2) c (μ.map (fun ω => q⁻¹ • X ω)) := by
  let T := fun z : Ω × ℝ => (z.1, (z.2 + Y z.1)/q + r)
  let Z := fun ω => q⁻¹ • (X ω + q • R)
  let A := fun p : E × ℝ => p.1 + p.2 • c
  have hm : Measurable T := by unfold T; fun_prop
  have hz : Measurable Z := by unfold Z; fun_prop
  have ha : Measurable A := by unfold A; fun_prop
  have hZ : (μ.withDensity (tilt q V ∘ Y)).map Z = μ.map (fun ω => q⁻¹ • X ω) := by
    change (μ.withDensity _).map ((fun x : E => q⁻¹ • x) ∘ (fun ω => X ω + q • R)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hshift, Measure.map_map (by fun_prop) hX]
    rfl
  have he : (fun z : Ω × ℝ => q⁻¹ • (X z.1 + Y z.1 • c + z.2 • c) + (R + r • c)) =
      (A ∘ Prod.map Z id) ∘ T := by
    funext z
    simp only [A, Z, T, Function.comp_apply, Prod.map_apply, id_eq,
      smul_add, inv_smul_smul₀ hq.ne', div_eq_inv_mul, mul_smul, add_smul]
    abel
  letI : SFinite (constantLaw q) := by unfold constantLaw; infer_instance
  rw [he, ← Measure.map_map (ha.comp (hz.prodMap measurable_id)) hm,
    joint_change μ hq hV hY, Measure.map_smul,
    ← Measure.map_map ha (hz.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hz measurable_id, Measure.map_id, hZ]
  rfl

/-- Joint centered Gaussian data after applying a continuous linear functional.
The cross term encodes Cov(X,Y) = -R, while V = Var(Y). -/
def GaussianPair (μ : Measure Ω) (X : Ω → E) (Y : Ω → ℝ) (R : E) (V : ℝ) : Prop :=
  ∀ L : E →L[ℝ] ℝ, ∃ U : ℝ, ∀ t s : ℝ, ∃ v : ℝ≥0,
    μ.map (fun ω => t * L (X ω) + s * Y ω) = gaussianReal 0 v ∧
    (v : ℝ) = t^2 * U + s^2 * V - 2*t*s*L R

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {Y : Ω → ℝ} {R : E} {V : ℝ}

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem pair_exp (h : GaussianPair μ X Y R V) (L : E →L[ℝ] ℝ) :
    ∃ U : ℝ, ∀ t s : ℝ, (∫ ω, Real.exp (t * L (X ω) + s * Y ω) ∂μ) =
      Real.exp ((t^2 * U + s^2 * V - 2*t*s*L R)/2) := by
  obtain ⟨U, hU⟩ := h L
  refine ⟨U, fun t s => ?_⟩
  obtain ⟨v, h₁, h₂⟩ := hU t s
  simpa only [mgf, one_mul, zero_mul, zero_add, one_pow, mul_one, h₂] using
    mgf_gaussianReal h₁ 1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem tilted_finite (h : GaussianPair μ X Y R V) (q : ℝ) :
    IsFiniteMeasure (μ.withDensity (tilt q V ∘ Y)) := by
  obtain ⟨U, hu⟩ := pair_exp h 0
  have he : mgf Y μ q = Real.exp (q^2*V/2) := by
    simpa [mgf] using hu 0 q
  have hi : Integrable (fun ω => Real.exp (q * Y ω)) μ :=
    mgf_pos_iff.mp (he.symm ▸ Real.exp_pos _)
  have hj : Integrable (fun ω => Real.exp (q * Y ω - q^2*V/2)) μ := by
    simp_rw [Real.exp_sub]
    exact hi.div_const _
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hj.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr hj

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem projected_mgf (h : GaussianPair μ X Y R V) (hY : Measurable Y)
    (q : ℝ) (L : E →L[ℝ] ℝ) :
    mgf (L ∘ X) μ = mgf (fun ω => L (X ω + q • R)) (μ.withDensity (tilt q V ∘ Y)) := by
  obtain ⟨U, hu⟩ := pair_exp h L
  funext t
  have hf : Measurable (tilt q V ∘ Y) := by unfold tilt; fun_prop
  have h₀ : mgf (L ∘ X) μ t = Real.exp (t^2*U/2) := by
    simpa [mgf] using hu t 0
  rw [h₀, mgf, integral_withDensity_eq_integral_toReal_smul hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let a := t*q*L R - q^2*V/2
  calc
    _ = Real.exp a * Real.exp ((t^2 * U + q^2 * V - 2*t*q*L R)/2) := by
      rw [← Real.exp_add]
      unfold a
      congr 1
      ring
    _ = _ := by
      rw [← hu t q, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      simp only [a, Function.comp_apply, tilt, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        map_add, map_smul, smul_eq_mul, ← Real.exp_add]
      congr 1
      ring

variable [CompleteSpace E]

/-- Cameron–Martin cancellation, proved from the joint Gaussian scalar laws
by comparing their moment generating functions in every direction. -/
theorem cancel_shift (h : GaussianPair μ X Y R V) (hX : Measurable X)
    (hY : Measurable Y) (q : ℝ) :
    (μ.withDensity (tilt q V ∘ Y)).map (fun ω => X ω + q • R) = μ.map X := by
  letI := tilted_finite h q
  symm
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨U, hu⟩ := pair_exp h L
  have hdom : integrableExpSet (L ∘ X) μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    have he : mgf (L ∘ X) μ t = Real.exp (t^2*U/2) := by
      simpa [mgf] using hu t 0
    rw [he]
    exact Real.exp_pos _
  have he := eqOn_complexMGF_of_mgf (projected_mgf h hY q L)
    (show (↑(1 : ℝ) * Complex.I) ∈ {z : ℂ | z.re ∈ interior (integrableExpSet (L ∘ X) μ)}
      by simp [hdom])
  rw [complexMGF_mul_I (L.continuous.measurable.comp hX).aemeasurable,
      complexMGF_mul_I (by fun_prop)] at he
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hX, Measure.map_map L.continuous.measurable (by fun_prop)]
  exact he

/-- Lemma B.1 in field coordinates, including the factor Q for the infinite
measure. Identifying X, Y and R from the conformal pullback and computing
their Gaussian covariance are the remaining disk-specific inputs. -/
theorem normalization {q r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    (hX : Measurable X) (hY : Measurable Y) (h : GaussianPair μ X Y R V) (c : E) :
    (μ.prod (FullField.constantMeasure q)).map (fun z : Ω × ℝ =>
      q⁻¹ • (X z.1 + Y z.1 • c + z.2 • c) + (R + r • c)) =
      ENNReal.ofReal q • FullField.law (q^2) c (μ.map (fun ω => q⁻¹ • X ω)) :=
  normalization_of_shift μ hq hV hY hX R c (cancel_shift h hX hY q)

/-- The probability calculation of Proposition 2.3. In disk notation, set
X = (q/Q) G' + H', Y = -H'(a), R = K(·,a), V = K(a,a), r = -V/2.
The common centered Gaussian law and its covariance still need to be
identified for the conformally transported fields. -/
theorem invariance_of_covariance {q r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    (hX : Measurable X) (hY : Measurable Y) (h : GaussianPair μ X Y R V) (c : E) :
    (μ.prod (constantLaw q)).map (fun z : Ω × ℝ =>
      q⁻¹ • X z.1 + R + (z.2 + Y z.1/q + r) • c) =
      FullField.law (q^2) c (μ.map (fun ω => q⁻¹ • X ω)) := by
  let T := fun z : Ω × ℝ => q⁻¹ • X z.1 + R + (z.2 + Y z.1/q + r) • c
  let D := fun s : ℝ => s / q
  have hm : Measurable T := by unfold T; fun_prop
  have hd : Measurable D := by unfold D; fun_prop
  have he : (fun z : Ω × ℝ => q⁻¹ • (X z.1 + Y z.1 • c + z.2 • c) + (R + r • c)) =
      T ∘ Prod.map id D := by
    funext z
    rcases z with ⟨ω, s⟩
    simp only [T, D, Function.comp_apply, Prod.map_apply, id_eq, div_eq_inv_mul, smul_add,
      add_smul, mul_smul]
    abel
  have hnorm := normalization hq hV hX hY h c
  rw [he, ← Measure.map_map hm (measurable_id.prodMap hd),
    ← Measure.map_prod_map _ _ measurable_id hd, Measure.map_id] at hnorm
  unfold D at hnorm
  rw [constant_scale hq, Measure.prod_smul_right, Measure.map_smul] at hnorm
  have hc := congrArg (fun ν : Measure E => (ENNReal.ofReal q)⁻¹ • ν) hnorm
  dsimp only at hc
  rwa [smul_smul, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    one_smul, one_smul] at hc

section Disk
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {X₀ : Ω → H} {R₀ : H}
open SequenceLaw

/-- In the two-block notation of the main theorem, the factor Q multiplies the
actual disk measure once the pulled-back centered law has been identified. -/
theorem liouville_normalization {q r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    (hX : Measurable X₀) (hY : Measurable Y) (h : GaussianPair μ X₀ Y R₀ V)
    (v w : ℕ → H) (c : H)
    (hdisk : μ.map (fun ω => q⁻¹ • X₀ ω) = (centered v w (source q) (source q)).toMeasure) :
    (μ.prod (FullField.constantMeasure q)).map (fun z : Ω × ℝ =>
      q⁻¹ • (X₀ z.1 + Y z.1 • c + z.2 • c) + (R₀ + r • c)) =
      ENNReal.ofReal q • liouville v w c q q := by
  rw [normalization hq hV hX hY h c, hdisk, liouville, reference, realize_prod]

/-- A corresponding conditional invariance statement at arbitrary bulk charge p. -/
theorem liouville_invariance {q r : ℝ} (hq : 0 < q) (hV : V = -2*r)
    (hX : Measurable X₀) (hY : Measurable Y) (h : GaussianPair μ X₀ Y R₀ V)
    (v w : ℕ → H) (c : H) (p : ℝ)
    (hdisk : μ.map (fun ω => q⁻¹ • X₀ ω) = (centered v w (source p) (source q)).toMeasure) :
    (μ.prod (constantLaw q)).map (fun z : Ω × ℝ =>
      q⁻¹ • X₀ z.1 + R₀ + (z.2 + Y z.1/q + r) • c) = liouville v w c p q := by
  rw [invariance_of_covariance hq hV hX hY h c, hdisk, liouville, reference, realize_prod]

end Disk

end
end DiskDet.HalfPlane
