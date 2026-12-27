import DiskDet.SubcriticalTranslation
import DiskDet.CriticalLength

/-! # Boundary length from exponential harmonic cutoffs

Smooth-shift covariance of a random limit follows from weak convergence
in probability of the cutoff lengths. The deterministic reference measure
may depend on the cutoff. Thus no choice of Wick normalization is needed
in the transport argument.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.ModeChange.Subcritical
open TranslationTail CriticalLength

namespace ModeCutoff

abbrev Length := FiniteMeasure Boundary

theorem shifted_poly {n N : ℕ} (hn : n ≤ N) (u x : Seq) (z : ℂ) :
    poly N (shift n u x) z = poly N x z + poly n u z := by
  unfold poly HarmonicEnergy.polynomial shift
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_subset (s₁ := Finset.range (2*n)) (s₂ := Finset.range (2*N))
    (f := fun j => (if j < 2*n then u j else 0) * HarmonicMass.mode j z)
    (Finset.range_mono (by omega)) (by
      intro j _ hj
      simp [Finset.mem_range] at hj
      simp [hj.not_gt]) |>.symm]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]

def tilt (s : ℝ) (n : ℕ) (u : Seq) (μ : Length) : Length :=
  ⟨(μ : Measure Boundary).withDensity
    (fun z => ENNReal.ofReal (Real.exp (s * poly n u z))), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have := continuous_poly n u
      have hi : Integrable (fun z : Boundary => Real.exp (s * poly n u z))
          (μ : Measure Boundary) :=
        (show Continuous (fun z : Boundary => Real.exp (s * poly n u z)) by
          fun_prop).integrable_of_hasCompactSupport (.of_compactSpace _)
      exact hi.lintegral_lt_top⟩⟩

theorem coe_tilt (s : ℝ) (n : ℕ) (u : Seq) (μ : Length) :
    (tilt s n u μ : Measure Boundary) = (μ : Measure Boundary).withDensity
      (fun z => ENNReal.ofReal (Real.exp (s * poly n u z))) := rfl

/-- The finite cutoff tilts the deterministic reference measure by the
exponential of the retained Gaussian harmonic polynomial. -/
def cutoff (B : ℕ → Length) (s : ℝ) (N : ℕ) (x : Seq) : Length :=
  tilt s N x (B N)

theorem measurable_cutoff (B : ℕ → Length) (s : ℝ) (N : ℕ) :
    Measurable (cutoff B s N) := by
  have hm : Measurable (fun p : Seq × Boundary =>
      ENNReal.ofReal (Real.exp (s * poly N p.1 p.2))) := by
    unfold poly HarmonicEnergy.polynomial
    have h (j : ℕ) := (HarmonicMass.continuous_mode j).measurable
    fun_prop
  unfold cutoff tilt
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [withDensity_apply _ ht]
  exact Measurable.lintegral_prod_right' (ν := (B N : Measure Boundary).restrict t) hm

theorem cutoff_shift (B : ℕ → Length) (s : ℝ) {n N : ℕ} (hn : n ≤ N) (u x : Seq) :
    cutoff B s N (shift n u x) = tilt s n u (cutoff B s N x) := by
  apply FiniteMeasure.toMeasure_injective
  change (tilt s N (shift n u x) (B N) : Measure Boundary) =
    (tilt s n u (tilt s N x (B N)) : Measure Boundary)
  have h₁ := continuous_poly N x
  have h₂ := continuous_poly n u
  rw [coe_tilt, coe_tilt, coe_tilt, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  rw [shifted_poly hn, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

def testWeight (s : ℝ) (n : ℕ) (u : Seq) : Boundary →ᵇ ℝ≥0 :=
  .mkOfCompact ⟨fun z => ⟨Real.exp (s * poly n u z), (Real.exp_pos _).le⟩,
    by have := continuous_poly n u; fun_prop⟩

theorem tilt_test (s : ℝ) (n : ℕ) (u : Seq) (μ : Length) (f : Boundary →ᵇ ℝ≥0) :
    (∫⁻ z, (f z : ℝ≥0∞) ∂(tilt s n u μ : Measure Boundary)) =
      ∫⁻ z, ((testWeight s n u * f) z : ℝ≥0∞) ∂(μ : Measure Boundary) := by
  have := continuous_poly n u
  rw [coe_tilt, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (f.continuous.measurable.coe_nnreal_ennreal)]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  rfl

theorem tilt_tendsto (s : ℝ) (n : ℕ) (u : Seq) {μs : ℕ → Length} {μ : Length}
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun N => tilt s n u (μs N)) atTop (𝓝 (tilt s n u μ)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  simp_rw [tilt_test]
  exact FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h _

variable {q β r : ℝ} {ζ : ℂ}

/-- A single a.s. convergent subsequence suffices. The exact product
Gaussian law transports the exceptional set across each fixed shift. -/
theorem covariance_of_subsequence (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (B : ℕ → Length) (K : Seq → Length) {v : ℕ → ℕ} (hv : StrictMono v)
    (h : ∀ᵐ x ∂base q β, Tendsto (fun i => cutoff B (speed q β) (v i) x)
      atTop (𝓝 (K x))) (n : ℕ) (u : Seq) :
    ∀ᵐ x ∂base q β, K (shift n u x) = tilt (speed q β) n u (K x) := by
  have ht : ∀ᵐ x ∂(base q β).map (shift n u),
      Tendsto (fun i => cutoff B (speed q β) (v i) x) atTop (𝓝 (K x)) := by
    rw [gaussian_translation hq hζ]
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  filter_upwards [h, ae_of_ae_map (measurable_shift n u).aemeasurable ht] with x hx hx'
  apply tendsto_nhds_unique hx'
  apply (tilt_tendsto _ _ _ hx).congr'
  filter_upwards [hv.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  exact (cutoff_shift B _ hi u x).symm

theorem covariance (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (B : ℕ → Length) (K : Seq → Length)
    (h : InProbability (base q β) (cutoff B (speed q β)) K) (n : ℕ) (u : Seq) :
    ∀ᵐ x ∂base q β, (K (shift n u x) : Measure Boundary) =
      (K x : Measure Boundary).withDensity
        (fun z => ENNReal.ofReal (Real.exp (speed q β * poly n u z))) := by
  obtain ⟨v,hv,ht⟩ := h id strictMono_id
  filter_upwards [covariance_of_subsequence hq hζ B K hv ht n u] with x hx
  rw [hx, coe_tilt]

def kernel (K : Seq → Length) (hm : Measurable K) :
    Kernel Seq Boundary := ⟨fun x => (K x : Measure Boundary), measurable_subtype_coe.comp hm⟩

/-- The biased cutoff limit satisfies C.1. Positivity, the single
normalizing moment and convergence of the approximations suffice. -/
theorem subcritical_translation (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (B : ℕ → Length) (K : Seq → Length)
    (hm : Measurable K)
    (h : InProbability (base q β) (cutoff B (speed q β)) K)
    (hp : ∀ᵐ x ∂base q β, (K x : Measure Boundary) Set.univ ≠ 0)
    (hi : Integrable (fun x => ((K x : Measure Boundary) Set.univ).toReal ^ r) (base q β)) :
    let P := (KernelLength.data (kernel K hm)).law q β r
    IsProbabilityMeasure P ∧ Formula P ζ q (speed q β) r := by
  refine KernelLength.subcritical_translation (kernel K hm) hq hζ ?_
    (covariance hq hζ B K h) hi
  filter_upwards [hp] with x hx
  exact ⟨hx, measure_ne_top (K x : Measure Boundary) _⟩

/-- Conditional control of the harmonic remainder for the limiting
biased law. The constant is independent of M. -/
theorem conditional_tail (hq : 0 < q) (hβ : 0 < β) (hζ : IsPrimitiveRoot ζ 3)
    (B : ℕ → Length) (K : Seq → Length) (hm : Measurable K)
    (h : InProbability (base q β) (cutoff B (speed q β)) K)
    (hp : ∀ᵐ x ∂base q β, (K x : Measure Boundary) Set.univ ≠ 0)
    (hi : Integrable (fun x => ((K x : Measure Boundary) Set.univ).toReal ^ r) (base q β))
    (M : ℕ) :
    let P := (KernelLength.data (kernel K hm)).law q β r
    let H := fun w => ∑' j, coeff j w • HarmonicMass.planeMode j
    (∀ᵐ w ∂P, HasSum (fun j => coeff j w • HarmonicMass.planeMode j) (H w)) ∧
    Integrable (fun w =>
      ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • HarmonicMass.planeMode j‖ ^ 2) P ∧
    ∀ᵐ w ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • HarmonicMass.planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * Real.pi * Real.exp (momentCost q (speed q β) r) / (M + 1) := by
  obtain ⟨hP,hF⟩ := subcritical_translation hq hζ B K hm h hp hi
  exact hF.conditional_tail (hζ.norm'_eq_one (by decide)) hq (by unfold speed; positivity) M

end ModeCutoff

/-- The rescaled Gaussian coordinates including the three-point insertion. -/
def affine (q β : ℝ) (x : Seq) : Seq := fun j => q⁻¹ * x j + mean q β j

theorem measurable_affine (q β : ℝ) : Measurable (affine q β) := by
  unfold affine
  fun_prop

theorem affine_coordinate (q β : ℝ) (x : Seq) (j : ℕ) :
    affine q β x j =
      (x j + β * insertion (⟨j, Nat.lt_succ_self j⟩ : Fin (j+1))) / q := by
  unfold affine mean
  ring

theorem standard_to_base (q β : ℝ) :
    (Loops.coordinateLaw 1).map (affine q β) = base q β := by
  unfold Loops.coordinateLaw base CameronMartin.sequence affine
  rw [Measure.infinitePi_map_pi _ (f := fun j t => q⁻¹ * t + mean q β j)
    (fun _ => by fun_prop)]
  congr 1
  funext j
  rw [show (fun t : ℝ => q⁻¹ * t + mean q β j) =
      (fun t => t + mean q β j) ∘ (fun t => q⁻¹ * t) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, mul_zero,
    gaussianReal_map_add_const, zero_add]
  congr 1
  apply NNReal.eq
  change (q⁻¹)^2 * (1 : NNReal).toReal = (q ^ 2)⁻¹
  simp

theorem partition_from_standard (d : Raw) (q β r : ℝ) :
    d.partition q β r = ∫⁻ x, ENNReal.ofReal (d.mass (affine q β x) ^ r)
      ∂Loops.coordinateLaw 1 := by
  have := d.measurable_mass
  rw [Raw.partition, ← standard_to_base, lintegral_map (by fun_prop) (measurable_affine _ _)]

/-- The biased law in C.1 is the pushforward of the original independent
standard Gaussian sequence tilted by the raw perimeter moment. -/
theorem law_from_standard (d : Raw) (q β r : ℝ) :
    d.law q β r = ((Loops.coordinateLaw 1).withDensity
      (d.bias r (d.partition q β r) ∘ affine q β)).map (d.state ∘ affine q β) := by
  rw [Raw.law, Raw.joint, ← standard_to_base,
    SequenceLaw.map_density_comp _ (measurable_affine _ _) (d.measurable_bias _ _),
    Measure.map_map d.measurable_state (measurable_affine _ _)]

end DiskDet.ModeChange.Subcritical
