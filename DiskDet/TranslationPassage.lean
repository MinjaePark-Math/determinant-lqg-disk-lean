import DiskDet.TranslationCritical
import DiskDet.ModeChangeCritical
import DiskDet.BoundaryBorel
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Passage of the concrete translation formula to the critical charge

All observables in the bounded translation test are continuous in the
full coefficient sequence, weak boundary probability measure and charges.
The positive perimeter normalizer and the unbounded translation density
are allowed to vary with the parameter.
-/

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace DiskDet.ModeChange.TranslationTail

attribute [local instance] boundarySecondCountable boundaryBorel

abbrev Record := (ℕ → ℝ) × ProbabilityMeasure Boundary

private theorem variable_integral {A : Type} [TopologicalSpace A]
    (F : A → Boundary → ℝ) (hF : Continuous (Function.uncurry F))
    (μ : A → ProbabilityMeasure Boundary) (hμ : Continuous μ) :
    Continuous (fun a => ∫ z, F a z ∂(μ a).toMeasure) := by
  have hc (a : A) : Continuous (F a) := hF.comp (continuous_const.prodMk continuous_id)
  have hi (a b : A) : Integrable (F a) (μ b).toMeasure :=
    (hc a).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [continuous_iff_continuousAt]
  intro a
  let f : Boundary →ᵇ ℝ := .mkOfCompact ⟨F a, hc a⟩
  have hlim : Tendsto (fun b => ∫ z, F a z ∂(μ b).toMeasure) (𝓝 a)
      (𝓝 (∫ z, F a z ∂(μ a).toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hμ).tendsto _
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hopen : IsOpen {p : A × Boundary | ‖F p.1 p.2 - F a p.2‖ < ε / 2} :=
    isOpen_lt (hF.sub ((hc a).comp continuous_snd)).norm continuous_const
  obtain ⟨u,v,hu,_,ha,hv,hsub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := a)) isCompact_univ hopen
      (by rintro ⟨b,z⟩ ⟨hb,_⟩; rw [Set.mem_singleton_iff] at hb
          change b = a at hb
          subst b
          simp [half_pos hε])
  filter_upwards [hu.mem_nhds (ha (Set.mem_singleton a)),
    Metric.tendsto_nhds.mp hlim _ (half_pos hε)] with b hb hdist
  refine lt_of_le_of_lt (dist_triangle _ (∫ z, F a z ∂(μ b).toMeasure) _) ?_
  have hle : dist (∫ z, F b z ∂(μ b).toMeasure) (∫ z, F a z ∂(μ b).toMeasure) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hi b b) (hi a b)]
    have hnorm := norm_integral_le_of_norm_le (integrable_const (μ := (μ b).toMeasure) (ε / 2))
      (f := fun z => F b z - F a z) (ae_of_all _ fun z =>
        (show ‖F b z - F a z‖ < ε / 2 from hsub
          (show (b,z) ∈ u ×ˢ v from ⟨hb, hv (Set.mem_univ z)⟩)).le)
    simpa using hnorm
  exact (add_lt_add_of_le_of_lt hle hdist).trans_eq (add_halves ε)

variable (n : ℕ) (u : ℕ → ℝ)

def mass (s : ℝ) (w : Record) :=
  ∫ z : Boundary, Real.exp (s * poly n u z) ∂w.2.toMeasure

theorem mass_pos (s : ℝ) (w : Record) : 0 < mass n u s w := by
  have := continuous_poly n u
  have hi : Integrable (fun z : Boundary => Real.exp (s * poly n u z)) w.2.toMeasure :=
    (show Continuous (fun z : Boundary => Real.exp (s * poly n u z)) by
      fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : Function.support (fun z : Boundary => Real.exp (s * poly n u z)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [mass, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi, hs,
    measure_univ]
  norm_num

theorem continuous_mass : Continuous (fun p : ℝ × Record => mass n u p.1 p.2) := by
  have := continuous_poly n u
  exact variable_integral (fun p : ℝ × Record => fun z => Real.exp (p.1 * poly n u z))
    (by unfold Function.uncurry; fun_prop) (fun p => p.2.2) (by fun_prop)

def tilted (s : ℝ) (w : Record) : ProbabilityMeasure Boundary := unitLength s n u w

theorem tilted_test (s : ℝ) (w : Record) (f : Boundary →ᵇ ℝ) :
    (∫ z, f z ∂(tilted n u s w).toMeasure) =
      (mass n u s w)⁻¹ * ∫ z : Boundary, Real.exp (s * poly n u z) * f z ∂w.2.toMeasure := by
  have := continuous_poly n u
  have hm : (weighted s n u w Set.univ).toReal = mass n u s w := by
    rw [mass, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => (Real.exp_pos _).le))
      (by fun_prop), weighted_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  change (∫ z, f z ∂(weighted s n u w Set.univ)⁻¹ • weighted s n u w) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, hm, smul_eq_mul, weighted_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rfl

theorem continuous_tilted : Continuous (fun p : ℝ × Record => tilted n u p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have := continuous_poly n u
  have h := variable_integral (fun q : ℝ × Record => fun z =>
    Real.exp (q.1 * poly n u z) * f z) (by unfold Function.uncurry; fun_prop)
    (fun q => q.2.2) (by fun_prop)
  simp_rw [tilted_test]
  exact (((continuous_mass n u).inv₀ (fun _ => (mass_pos _ _ _ _).ne')).mul h).tendsto _

/-- Boundary precision, perimeter speed and perimeter exponent. -/
abbrev Parameters := ℝ × ℝ × ℝ

def transport (p : Parameters × Record) : Record :=
  ((fun j => p.2.1 j + if j < 2*n then u j else 0), tilted n u p.1.2.1 p.2)

theorem continuous_transport : Continuous (transport n u) := by
  have ht := (continuous_tilted n u).comp
    (show Continuous (fun p : Parameters × Record => (p.1.2.1, p.2)) by fun_prop)
  unfold transport
  refine Continuous.prodMk ?_ ht
  · apply continuous_pi
    intro i
    exact (((continuous_apply i).comp continuous_fst).comp continuous_snd).add continuous_const


variable (ζ : ℂ)

def densityNN (p : Parameters × Record) : ℝ≥0 :=
  (Real.exp (p.1.1^2 * (pairing (projection coeff n p.2) (poly n u) -
    pairing (poly n u) (poly n u) / 2) - p.1.2.1 * markSum ζ (poly n u)) *
      mass n u (-p.1.2.1) p.2 ^ p.1.2.2).toNNReal

theorem continuous_densityNN : Continuous (densityNN n u ζ) := by
  have hp : Continuous (fun p : Parameters × Record =>
      pairing (projection coeff n p.2) (poly n u)) := by
    unfold projection pairing poly
    simp only [HarmonicEnergy.polynomial_pairing]
    change Continuous (fun p : Parameters × Record => ∑ j ∈ Finset.range (2*n), p.2.1 j * u j)
    fun_prop
  have hm : Continuous (fun p : Parameters × Record => mass n u (-p.1.2.1) p.2) :=
    (continuous_mass n u).comp (show Continuous (fun p : Parameters × Record =>
      (-p.1.2.1,p.2)) by fun_prop)
  have hr := hm.rpow (show Continuous (fun p : Parameters × Record => p.1.2.2) by fun_prop)
    (fun _ => Or.inl (mass_pos _ _ _ _).ne')
  unfold densityNN
  exact continuous_real_toNNReal.comp ((by fun_prop : Continuous
    (fun p : Parameters × Record => Real.exp (p.1.1^2 *
      (pairing (projection coeff n p.2) (poly n u) - pairing (poly n u) (poly n u) / 2) -
      p.1.2.1 * markSum ζ (poly n u)))).mul hr)

theorem densityNN_coe (p : Parameters) (w : Record) :
    (densityNN n u ζ (p,w) : ℝ≥0∞) = ENNReal.ofReal
      (Real.exp (p.1^2 * (pairing (projection coeff n w) (poly n u) -
        pairing (poly n u) (poly n u) / 2) - p.2.1 * markSum ζ (poly n u)) *
        perimeter length p.2.1 (poly n u) w ^ p.2.2) := rfl

variable {ι : Type*} {l : Filter ι} {P : ProbabilityMeasure Record}
  {Q : ι → ProbabilityMeasure Record} {p : Parameters} {a : ι → Parameters}

private theorem paired_tendsto (hp : Tendsto a l (𝓝 p)) (hP : Tendsto Q l (𝓝 P)) :
    Tendsto (fun i => Critical.paired (a i) (Q i)) l (𝓝 (Critical.paired p P)) := by
  have he (b : Parameters) (μ : ProbabilityMeasure Record) :
      Critical.paired b μ = (diracProba b).prod μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Critical.paired, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    exact (Measure.dirac_prod b).symm
  simp_rw [he]
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (((continuous_diracProba.tendsto _).comp hp).prodMk_nhds hP)

variable [l.NeBot]

/-- The translation identity is closed under weak convergence of the actual
pair laws and ordinary convergence of the three real parameters. -/
theorem formula_limit (hp : Tendsto a l (𝓝 p)) (hP : Tendsto Q l (𝓝 P))
    (h : ∀ i, Formula (Q i).toMeasure ζ (a i).1 (a i).2.1 (a i).2.2) :
    Formula P.toMeasure ζ p.1 p.2.1 p.2.2 := by
  letI : MetricSpace Record := metrizableSpaceMetric Record
  intro m v
  have hs (i : ι) : (Q i).toMeasure.map (fun x => transport m v (a i,x)) =
      (Q i).toMeasure.withDensity (fun x => (densityNN m v ζ (a i,x) : ℝ≥0∞)) :=
    h i m v
  have ht := Critical.translation_limit (E := Record) (B := Parameters) (μs := Q) (μ := P)
    (βs := a) (β := p) (l := l) (T := transport m v) (D := densityNN m v ζ)
    (paired_tendsto hp hP) (continuous_transport m v) (continuous_densityNN m v ζ) hs
  exact ht

/-- Critical C.1 at precision two with the reciprocal perimeter. -/
theorem critical_formula {β : ι → ℝ} (hb : Tendsto β l (𝓝 2))
    (hP : Tendsto Q l (𝓝 P))
    (h : ∀ i, Formula (Q i).toMeasure ζ (boundaryCharge (β i))
      (speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2)) :
    Formula P.toMeasure ζ 2 2 (-1) := by
  have hq : Tendsto (fun i => boundaryCharge (β i)) l (𝓝 2) := by
    have h₀ := ((tendsto_const_nhds (x := (2 : ℝ))).div hb (by norm_num)).add (hb.div_const 2)
    rw [show (2:ℝ) / 2 + 2 / 2 = 2 by norm_num] at h₀
    exact h₀
  have hs : Tendsto (fun i => speed (boundaryCharge (β i)) (β i)) l (𝓝 2) := by
    have h₀ := (hb.mul hq).div_const 2
    rw [show (2:ℝ) * 2 / 2 = 2 by norm_num] at h₀
    exact h₀
  have hr : Tendsto (fun i => 4 / (β i)^2 - 2) l (𝓝 (-1)) := by
    have h₀ := ((tendsto_const_nhds (x := (4:ℝ))).div (hb.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (2:ℝ)))
    rw [show (4:ℝ) / 2^2 - 2 = -1 by norm_num] at h₀
    exact h₀
  have ht := formula_limit ζ (Q := Q) (P := P) (p := (2, 2, -1)) (l := l)
    (a := fun i => (boundaryCharge (β i), speed (boundaryCharge (β i)) (β i),
      4 / (β i)^2 - 2)) (hq.prodMk_nhds (hs.prodMk_nhds hr)) hP h
  exact ht

omit [l.NeBot] in
private theorem prefix_tendsto (M : ℕ) (hP : Tendsto Q l (𝓝 P)) :
    Tendsto (fun i => prefixLaw (Q i).toMeasure M) l (𝓝 (prefixLaw P.toMeasure M)) := by
  have hc : Continuous (fun w : Record => SequenceLaw.firstModes (2*M) w.1) := by
    unfold SequenceLaw.firstModes
    fun_prop
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hP hc
  exact ht

/-- For C.2 at a fixed cutoff, both the critical translation formula and the
weak convergence of the mode marginals follow from the joint limit. -/
theorem critical_density_limit [l.IsCountablyGenerated] (M : ℕ) (hζ : IsPrimitiveRoot ζ 3)
    {β : ι → ℝ} (hpos : ∀ i, 0 < β i) (hb : Tendsto β l (𝓝 2))
    (hP : Tendsto Q l (𝓝 P))
    (h : ∀ i, Formula (Q i).toMeasure ζ (boundaryCharge (β i))
      (speed (boundaryCharge (β i)) (β i)) (4 / (β i)^2 - 2)) :
    TendstoLocallyUniformly
      (fun i => expectedPower (K := 2*M) (Q i).toMeasure (speed (boundaryCharge (β i)) (β i))
        (4 / (β i)^2 - 2)) (expectedPower P.toMeasure 2 (-1)) l :=
  critical_expectations (P := P.toMeasure) (Q := fun i => (Q i).toMeasure) (l := l)
    M hζ β hpos hb (critical_formula ζ hb hP h) h (prefix_tendsto M hP)

end DiskDet.ModeChange.TranslationTail
