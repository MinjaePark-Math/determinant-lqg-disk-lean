import DiskDet.TranslationTail
import DiskDet.CameronMartin

/-! # Subcritical boundary translation

The shifted product Gaussian law gives the exact Cameron–Martin factor.
Equivariance of an unnormalized random boundary length then gives the
perimeter correction and the normalized joint-state transformation.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real
noncomputable section
namespace DiskDet.ModeChange.Subcritical
open TranslationTail Gaussian SequenceLaw CameronMartin

abbrev Seq := ℕ → ℝ

def shift (n : ℕ) (u x : Seq) : Seq := fun j => x j + if j < 2*n then u j else 0

theorem measurable_shift (n : ℕ) (u : Seq) : Measurable (shift n u) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply j).add measurable_const

theorem shift_inverse (n : ℕ) (u x : Seq) : shift n (-u) (shift n u x) = x := by
  funext j
  by_cases hj : j < 2*n <;> simp [shift, hj]

variable {q β r s : ℝ} {ζ : ℂ}

/-- Exact change of density for a finite displacement on an infinite
Gaussian sequence with arbitrary (possibly nonsummable) means. -/
theorem sequence_shift (hq : 0 < q) (m : Seq) (n : ℕ) (u : Seq) :
    (CameronMartin.sequence q m).map (shift n u) = (CameronMartin.sequence q m).withDensity
      (fun x => ENNReal.ofReal (likelihood q q (firstModes (2*n) m)
        (firstModes (2*n) m + firstModes (2*n) u) (firstModes (2*n) x))) := by
  let N := 2*n
  let a := firstModes N m
  let b := firstModes N m + firstModes N u
  let R := CameronMartin.sequence q (fun k => m (N+k))
  have hs : ((modes q a).prod R).map joinBlocks = CameronMartin.sequence q m :=
    join_law N (fun j => gaussianReal (m j) (variance q))
  have ht : ((modes q b).prod R).map joinBlocks = (CameronMartin.sequence q m).map (shift n u) := by
    unfold CameronMartin.sequence shift
    rw [Measure.infinitePi_map_pi _ (f := fun i x => x + if i < 2*n then u i else 0)
      (fun _ => measurable_id.add_const _)]
    simp_rw [gaussianReal_map_add_const]
    simpa [modes, R, a, b, CameronMartin.sequence, N, firstModes, Pi.add_def,
      Nat.not_lt_of_ge (Nat.le_add_right _ _)] using
      join_law (2*n) (fun j => gaussianReal (m j + if j < 2*n then u j else 0) (variance q))
  have hmw : Measurable (fun y => ENNReal.ofReal (likelihood q q a b y)) := by
    unfold likelihood ratio
    fun_prop
  have hpre : (fun x => ENNReal.ofReal (likelihood q q a b (firstModes N x))) ∘ joinBlocks =
      fun z : (Fin N → ℝ) × Seq => ENNReal.ofReal (likelihood q q a b z.1) := by
    funext z
    have he : firstModes N (joinBlocks z) = z.1 := by
      funext i
      simp only [firstModes, joinBlocks, finSumNatEquiv_symm_apply_fin, Sum.elim_inl]
    exact congrArg (fun x => ENNReal.ofReal (likelihood q q a b x)) he
  letI : IsProbabilityMeasure (modes q a) := by unfold modes; infer_instance
  letI : IsProbabilityMeasure R := by unfold R CameronMartin.sequence; infer_instance
  have hmx : Measurable (fun x => ENNReal.ofReal (likelihood q q a b (firstModes N x))) :=
    hmw.comp (measurable_firstModes N)
  rw [← ht, ← hs, map_density_comp _ measurable_join hmx]
  rw [hpre, ← prod_withDensity_left hmw, weighted_modes hq hq]

def mean (q β : ℝ) (j : ℕ) := (β / q) * insertion (⟨j, Nat.lt_succ_self j⟩ : Fin (j+1))

def base (q β : ℝ) := CameronMartin.sequence q (mean q β)

instance (q β : ℝ) : IsProbabilityMeasure (base q β) := by
  unfold base CameronMartin.sequence
  infer_instance

def exponent (ζ : ℂ) (q s : ℝ) (n : ℕ) (u x : Seq) :=
  q^2 * (pairing (poly n x) (poly n u) - pairing (poly n u) (poly n u) / 2) -
    s * markSum ζ (poly n u)

theorem exponent_measurable (ζ : ℂ) (q s : ℝ) (n : ℕ) (u : Seq) :
    Measurable (exponent ζ q s n u) := by
  unfold exponent pairing poly
  simp only [HarmonicEnergy.polynomial_pairing]
  fun_prop

theorem exponent_eq (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3) (β : ℝ) (n : ℕ) (u x : Seq) :
    likelihood q q (firstModes (2*n) (mean q β))
      (firstModes (2*n) (mean q β) + firstModes (2*n) u) (firstModes (2*n) x) =
    Real.exp (exponent ζ q (speed q β) n u x) := by
  have hp (z : ℂ) : poly n u z = polynomial (firstModes (2*n) u) z := by
    unfold poly HarmonicEnergy.polynomial polynomial
    rw [← Fin.sum_univ_eq_sum_range (fun j => u j * HarmonicMass.mode j z)]
    rfl
  have hm : markSum ζ (poly n u) = 2 * ∑ i, firstModes (2*n) u i * insertion i := by
    rw [mark_pairing hζ, markSum, hp, hp, hp, marks]
    ring
  rw [likelihood_formula, div_self hq.ne', one_pow, one_mul, exponent, hm]
  congr 1
  unfold pairing poly
  rw [HarmonicEnergy.polynomial_pairing, HarmonicEnergy.polynomial_pairing,
    ← Fin.sum_univ_eq_sum_range (fun j => x j * u j),
    ← Fin.sum_univ_eq_sum_range (fun j => u j * u j)]
  simp only [energy, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (q^2 * (x i - (β/q) * insertion i)^2 -
    q^2 * (x i - ((β/q) * insertion i + u i))^2) / 2 =
    q^2 * (x i * u i - u i * u i / 2) - speed q β * (2 * (u i * insertion i))
  unfold speed
  field_simp
  ring

theorem gaussian_translation (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3) (β : ℝ)
    (n : ℕ) (u : Seq) :
    (base q β).map (shift n u) = (base q β).withDensity
      (fun x => ENNReal.ofReal (Real.exp (exponent ζ q (speed q β) n u x))) := by
  unfold base
  rw [sequence_shift hq]
  simp_rw [exponent_eq hq hζ]

/-- A random raw length specified by its positive finite mass and its
normalized boundary measure. -/
structure Raw where
  mass : Seq → ℝ
  unit : Seq → {μ : Measure Boundary // IsProbabilityMeasure μ}
  measurable_mass : Measurable mass
  measurable_unit : Measurable unit
  pos : ∀ x, 0 < mass x

namespace Raw

variable (d : Raw)

def state (x : Seq) : State := (x, d.unit x)

theorem measurable_state : Measurable d.state :=
  measurable_id.prodMk d.measurable_unit

def raw (x : Seq) : Measure Boundary := ENNReal.ofReal (d.mass x) • length (d.state x)

def Equivariant (μ : Measure Seq) (s : ℝ) : Prop :=
  ∀ n u, ∀ᵐ x ∂μ, d.raw (shift n u x) = (d.raw x).withDensity
    (fun z => ENNReal.ofReal (Real.exp (s * poly n u z)))

variable {μ : Measure Seq}

theorem raw_shift (he : d.Equivariant μ s) (n : ℕ) (u : Seq) :
    ∀ᵐ x ∂μ, d.raw (shift n u x) =
      ENNReal.ofReal (d.mass x) • weighted s n u (d.state x) := by
  filter_upwards [he n u] with x hx
  rw [hx, weighted_apply, raw, withDensity_smul_measure]

theorem mass_shift (he : d.Equivariant μ s) (n : ℕ) (u : Seq) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (d.mass (shift n u x)) =
      ENNReal.ofReal (d.mass x) * weighted s n u (d.state x) Set.univ := by
  filter_upwards [d.raw_shift he n u] with x hx
  have h := congrArg (fun ρ : Measure Boundary => ρ Set.univ) hx
  simpa [raw, Measure.smul_apply] using h

theorem state_shift (he : d.Equivariant μ s) (n : ℕ) (u : Seq) :
    translate s n u ∘ d.state =ᵐ[μ] d.state ∘ shift n u := by
  filter_upwards [d.raw_shift he n u, d.mass_shift he n u] with x hx hm
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (weighted s n u (d.state x) Set.univ)⁻¹ • weighted s n u (d.state x) =
    length (d.state (shift n u x))
  have hp (v) := (ENNReal.ofReal_pos.mpr (d.pos v)).ne'
  have hi := congrArg (fun ρ : Measure Boundary =>
    (ENNReal.ofReal (d.mass (shift n u x)))⁻¹ • ρ) hx
  simp only [raw, smul_smul, ENNReal.inv_mul_cancel (hp _) ENNReal.ofReal_ne_top,
    one_smul] at hi
  rw [hm, ENNReal.mul_inv (.inl (hp x)) (.inl ENNReal.ofReal_ne_top),
    mul_comm _ ((weighted s n u (d.state x)) Set.univ)⁻¹, ENNReal.inv_mul_cancel_right (hp x) ENNReal.ofReal_ne_top] at hi
  exact hi.symm

theorem reverse_mass (he : d.Equivariant μ s) (n : ℕ) (u : Seq) :
    ∀ᵐ x ∂μ, d.mass (shift n (-u) x) =
      d.mass x * perimeter length s (poly n u) (d.state x) := by
  have hp : poly n (-u) = fun z => -poly n u z := by
    funext z
    simp [poly, HarmonicEnergy.polynomial, Finset.sum_neg_distrib]
  filter_upwards [d.mass_shift he n (-u)] with x hx
  rw [weighted_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hx
  simp only [hp, mul_neg, ← neg_mul] at hx
  have := continuous_poly n u
  have h := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (d.pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (d.pos _).le] at h
  rw [perimeter, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop)]
  exact h

def bias (r : ℝ) (Z : ℝ≥0∞) (x : Seq) := ENNReal.ofReal (d.mass x ^ r) * Z⁻¹

theorem measurable_bias (r : ℝ) (Z : ℝ≥0∞) : Measurable (d.bias r Z) := by
  have := d.measurable_mass
  unfold bias
  fun_prop

theorem bias_shift (he : d.Equivariant μ s) (n : ℕ) (u : Seq) (r : ℝ) (Z : ℝ≥0∞) :
    ∀ᵐ x ∂μ, d.bias r Z (shift n (-u) x) =
      d.bias r Z x * ENNReal.ofReal (perimeter length s (poly n u) (d.state x) ^ r) := by
  filter_upwards [d.reverse_mass he n u] with x hx
  have hp : 0 < perimeter length s (poly n u) (d.state x) :=
    pos_of_mul_pos_right (hx ▸ d.pos (shift n (-u) x)) (d.pos x).le
  rw [bias, hx, Real.mul_rpow (d.pos x).le hp.le, ENNReal.ofReal_mul
    (Real.rpow_pos_of_pos (d.pos x) _).le, bias, mul_right_comm]

def density (ζ : ℂ) (q s r : ℝ) (n : ℕ) (u : Seq) (w : State) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (exponent ζ q s n u w.1) * perimeter length s (poly n u) w ^ r)

theorem measurable_density (ζ : ℂ) (q s r : ℝ) (n : ℕ) (u : Seq) :
    Measurable (density ζ q s r n u) := by
  have hx := exponent_measurable ζ q s n u
  have hp := measurable_perimeter (ν := length) (s := s) (continuous_poly n u)
  unfold density
  fun_prop

theorem translated_bias (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (he : d.Equivariant (base q β) (speed q β)) (n : ℕ) (u : Seq) (r : ℝ) (Z : ℝ≥0∞) :
    ((base q β).withDensity (d.bias r Z)).map (shift n u) =
      ((base q β).withDensity (d.bias r Z)).withDensity
        (density ζ q (speed q β) r n u ∘ d.state) := by
  have hb := d.measurable_bias r Z
  have hc := hb.comp (measurable_shift n (-u))
  have hpush : ((base q β).withDensity (d.bias r Z)).map (shift n u) =
      ((base q β).map (shift n u)).withDensity (d.bias r Z ∘ shift n (-u)) := by
    rw [map_density_comp _ (measurable_shift n u) hc]
    simp only [Function.comp_def, shift_inverse]
  have hexp : Measurable (fun x => ENNReal.ofReal
      (Real.exp (exponent ζ q (speed q β) n u x))) :=
    (exponent_measurable ζ q (speed q β) n u).exp.ennreal_ofReal
  rw [hpush, gaussian_translation hq hζ, ← withDensity_mul _ hexp hc,
    ← withDensity_mul _ hb ((measurable_density _ _ _ _ _ _).comp d.measurable_state)]
  apply withDensity_congr_ae
  filter_upwards [d.bias_shift he n u r Z] with x hx
  simp only [Pi.mul_apply, Function.comp_apply, hx, density, state,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

def joint (q β r : ℝ) (Z : ℝ≥0∞) : Measure State :=
  ((base q β).withDensity (d.bias r Z)).map d.state

/-- The exact normalized pair law satisfies the translation formula.
Smooth-shift covariance of the raw length suffices. -/
theorem formula (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (he : d.Equivariant (base q β) (speed q β)) (r : ℝ) (Z : ℝ≥0∞) :
    Formula (d.joint q β r Z) ζ q (speed q β) r := by
  intro n u
  change (d.joint q β r Z).map (translate (speed q β) n u) =
    (d.joint q β r Z).withDensity (density ζ q (speed q β) r n u)
  rw [joint, Measure.map_map (measurable_translate _ _ _) d.measurable_state,
    Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le (d.state_shift he n u)),
    ← Measure.map_map d.measurable_state (measurable_shift _ _),
    d.translated_bias hq hζ he, map_density_comp _ d.measurable_state
      (measurable_density _ _ _ _ _ _)]

/-- The normalizing moment in the subcritical bias. -/
def partition (q β r : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (d.mass x ^ r) ∂base q β

def law (q β r : ℝ) := d.joint q β r (d.partition q β r)

theorem partition_ne_zero (q β r : ℝ) : d.partition q β r ≠ 0 := by
  intro h
  have := d.measurable_mass
  have hm : Measurable (fun x => ENNReal.ofReal (d.mass x ^ r)) := by fun_prop
  obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff hm).mp h).exists
  exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (d.pos x) r)).ne' hx

theorem law_probability (hi : Integrable (fun x => d.mass x ^ r) (base q β)) :
    IsProbabilityMeasure (d.law q β r) := by
  constructor
  rw [law, joint, Measure.map_apply d.measurable_state MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold bias
  have := d.measurable_mass
  rw [lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_inv_cancel (d.partition_ne_zero q β r) hi.lintegral_lt_top.ne

/-- Lemma C.1 for the explicit biased subcritical law, including its
probability normalization. The finite normalizing moment is the sole
integrability input. -/
theorem subcritical_translation (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (he : d.Equivariant (base q β) (speed q β))
    (hi : Integrable (fun x => d.mass x ^ r) (base q β)) :
    IsProbabilityMeasure (d.law q β r) ∧ Formula (d.law q β r) ζ q (speed q β) r :=
  ⟨d.law_probability hi, d.formula hq hζ he r _⟩


theorem conditional_cosh (hq : 0 < q) (hβ : 0 < β) (hζ : IsPrimitiveRoot ζ 3)
    (he : d.Equivariant (base q β) (speed q β))
    (hi : Integrable (fun x => d.mass x ^ r) (base q β))
    {j M n : ℕ} (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let P := d.law q β r
    let ξ := fun w => pairing (projection coeff n w) (HarmonicMass.mode j)
    Integrable (fun w => Real.cosh (ξ w)) P ∧
    ∀ᵐ w ∂P, P[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * speed q β * (3 + |r|)) / q^2) := by
  obtain ⟨hP,h⟩ := d.subcritical_translation hq hζ he hi
  exact h.conditional_cosh (hζ.norm'_eq_one (by decide)) hq (by unfold speed; positivity) hjn hMn

end Raw

namespace KernelLength

variable (K : Kernel Seq Boundary)

def good := {x | K x Set.univ ≠ 0 ∧ K x Set.univ ≠ ⊤}

theorem measurable_good : MeasurableSet (good K) :=
  (K.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)).compl.inter
    (K.measurable_coe MeasurableSet.univ (measurableSet_singleton ⊤)).compl

open Classical in
def fixed (x : Seq) : Measure Boundary :=
  if x ∈ good K then K x else Measure.dirac (⟨1, by simp⟩ : Boundary)

theorem measurable_fixed : Measurable (fixed K) := by
  classical
  exact K.measurable.piecewise (measurable_good K) measurable_const

theorem fixed_total (x : Seq) : fixed K x Set.univ ≠ 0 ∧ fixed K x Set.univ ≠ ⊤ := by
  unfold fixed
  split
  · exact ‹x ∈ good K›
  · simp

/-- Normalize the kernel, filling in an arbitrary probability only on
the exceptional set where the mass is zero or infinite. -/
def data : Raw where
  mass := fun x => (fixed K x Set.univ).toReal
  unit := fun x => ⟨(fixed K x Set.univ)⁻¹ • fixed K x, ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (fixed_total K x).1 (fixed_total K x).2⟩⟩
  measurable_mass :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_fixed K)).ennreal_toReal
  measurable_unit := by
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_fixed K)).inv.mul
      ((Measure.measurable_coe ht).comp (measurable_fixed K))
  pos := fun x => ENNReal.toReal_pos (fixed_total K x).1 (fixed_total K x).2

theorem raw_eq {x : Seq} (hx : x ∈ good K) : (data K).raw x = K x := by
  change ENNReal.ofReal (fixed K x Set.univ).toReal •
    ((fixed K x Set.univ)⁻¹ • fixed K x) = K x
  rw [ENNReal.ofReal_toReal (fixed_total K x).2, smul_smul,
    ENNReal.mul_inv_cancel (fixed_total K x).1 (fixed_total K x).2, one_smul,
    fixed, if_pos hx]

/-- The subcritical identity for an arbitrary measurable raw length
kernel, with finite positive mass needed only almost surely. -/
theorem subcritical_translation (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (hK : ∀ᵐ x ∂base q β, x ∈ good K)
    (he : ∀ n u, ∀ᵐ x ∂base q β, K (shift n u x) = (K x).withDensity
      (fun z => ENNReal.ofReal (Real.exp (speed q β * poly n u z))))
    (hi : Integrable (fun x => (K x Set.univ).toReal ^ r) (base q β)) :
    IsProbabilityMeasure ((data K).law q β r) ∧
      Formula ((data K).law q β r) ζ q (speed q β) r := by
  apply (data K).subcritical_translation hq hζ
  · intro n u
    have hg : ∀ᵐ x ∂(base q β).map (shift n u), x ∈ good K := by
      rw [gaussian_translation hq hζ]
      exact (withDensity_absolutelyContinuous _ _).ae_le hK
    filter_upwards [hK, he n u, ae_of_ae_map (measurable_shift n u).aemeasurable hg]
      with x hx ht hx'
    rw [raw_eq K hx', raw_eq K hx, ht]
  · apply hi.congr
    filter_upwards [hK] with x hx
    change (K x Set.univ).toReal ^ r = (fixed K x Set.univ).toReal ^ r
    rw [fixed, if_pos hx]

end KernelLength
end DiskDet.ModeChange.Subcritical
