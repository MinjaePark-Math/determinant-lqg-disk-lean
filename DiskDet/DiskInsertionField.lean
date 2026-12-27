import DiskDet.DiskInsertions
import DiskDet.HarmonicParseval

/-! # The full three-insertion field

The deterministic logarithm is represented by an actual planar L² function.
Adding it to the Sobolev field and projecting gives the finite translated
law, simultaneously at all cutoffs. -/

open MeasureTheory Filter Topology
open scoped ENNReal Real
namespace DiskDet.DiskInsertions
open Sobolev SequenceLaw ModeChange HarmonicMass
noncomputable section

/-- The harmonic coefficient sequence for the three boundary marks. -/
def logCoeff (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 3 ∣ j/2 + 1 then
    3 / 2 * Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) else 0

theorem logCoeff_fin {K : ℕ} (i : Fin K) : logCoeff i.val = insertion i := rfl

theorem log_summable : Summable (fun j => logCoeff j • planeMode j) := by
  apply summable_series
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
    (plane_summable.mul_left (9 / 2))
  intro j
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold logCoeff
  split
  · rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) (j / 2)]
  · norm_num

def logPlane : Plain := ∑' j, logCoeff j • planeMode j

def logField : H0 := observe logPlane

private theorem log_sum_even (M : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (2*M), logCoeff j * mode j z) = logCut M z := by
  rw [← insertion_eq, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem log_sum (n : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range n, logCoeff j * mode j z) = logCut ((n+1)/2) z := by
  rw [← log_sum_even]
  rcases Nat.even_or_odd n with ⟨m,hm⟩ | ⟨m,hm⟩
  · rw [show 2*((n+1)/2) = n by omega]
  · rw [show 2*((n+1)/2) = n+1 by omega, Finset.sum_range_succ,
      show logCoeff n = 0 from if_neg (by omega), zero_mul, add_zero]

/-- The series is the zero extension of the actual logarithm, with the
identity understood as equality of representatives almost everywhere. -/
theorem logPlane_ae :
    (logPlane : ℂ → ℝ) =ᵐ[volume] D.indicator (fun z => -Real.log ‖1 - z^3‖) := by
  apply identify_series logCoeff _ log_summable.hasSum
  intro z hz
  have ht : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2*n)] with m hm
    omega
  simp_rw [log_sum]
  exact (logCut_tendsto (mem_ball_zero_iff.mp hz)).comp ht

theorem logField_hasSum : HasSum (fun j => logCoeff j • harmonicImage j) logField := by
  simpa only [Function.comp_apply, map_smul, harmonicImage, logField, logPlane] using
    (log_summable.hasSum.mapL observe)

private theorem zero_probe (f : H0 →L[ℝ] ℝ) (h : ∀ j, f (harmonicImage j) = 0) :
    f logField = 0 := by
  have hm := logField_hasSum.mapL f
  simp only [map_smul, h, smul_zero] at hm
  exact hm.unique hasSum_zero

private theorem mode_probe (f : H0 →L[ℝ] ℝ) (i : ℕ)
    (h : ∀ j, f (harmonicImage j) = if i = j then 1 else 0) :
    f logField = logCoeff i := by
  have hm := logField_hasSum.mapL f
  simp only [map_smul, h, smul_eq_mul, mul_ite, mul_one, mul_zero] at hm
  refine hm.unique ((hasSum_ite_eq i (logCoeff i)).congr_fun fun j => ?_)
  by_cases h : i = j <;> simp [h, Ne.symm]

/-- The bulk and constant coordinates annihilate the logarithm. The
harmonic coordinates give the expected Fourier coefficients. -/
theorem coordinates_translate (B : SmoothBasis) (W : H0) (t : ℝ) :
    coordinates B (W + t • logField) =
    (((coordinates B W).1.1, (coordinates B W).1.2 + t • logCoeff), (coordinates B W).2) := by
  let P := probes B.e B.ortho
  have h₁ : FixedBoundary.coefficients P.bulk (W + t • logField) =
      FixedBoundary.coefficients P.bulk W := by
    funext i
    simp only [FixedBoundary.coefficients, map_add, map_smul,
      zero_probe (P.bulk i) (P.bulk_w i), smul_zero, add_zero]
  have h₂ (V : H0) : FixedBoundary.coefficients P.harmonic (V + t • logField) =
      FixedBoundary.coefficients P.harmonic V + t • logCoeff := by
    funext i
    simp only [FixedBoundary.coefficients, map_add, map_smul,
      mode_probe (P.harmonic i) i (P.harmonic_w i), Pi.add_apply, Pi.smul_apply]
  have h₃ (V : H0) : P.constant (V + t • logField) = P.constant V := by
    rw [map_add, map_smul, zero_probe P.constant P.constant_w, smul_zero, add_zero]
  have ht (V : H0) : W + t • logField - V = W - V + t • logField := by abel
  change TwoCharge.decode P (W + t • logField) =
    (((TwoCharge.decode P W).1.1, (TwoCharge.decode P W).1.2 + t • logCoeff),
      (TwoCharge.decode P W).2)
  simp only [TwoCharge.decode, h₁, ht, h₂, h₃]

local instance (q : ℝ) : IsProbabilityMeasure (source q) := by unfold source; infer_instance
local instance (q : ℝ) : SFinite (TwoCharge.constantLaw q) := by
  unfold TwoCharge.constantLaw
  infer_instance
local instance (q β : ℝ) : SFinite (insertedConstant q β) := by
  unfold insertedConstant
  infer_instance

/-- The two centered Gaussian blocks and the new scalar intensity. -/
def insertedBase (q β : ℝ) : Measure TwoCharge.Sample :=
  ((source q).prod (source q)).prod (insertedConstant q β)

/-- The law of the full field obtained by adding `β S / q` to the two
Gaussian blocks plus the free scalar with exponent `3 s - q²`. -/
def insertedField (B : SmoothBasis) (q β : ℝ) : Measure H0 :=
  (insertedBase q β).map (fun z =>
    TwoCharge.realize (bulk B.e) harmonicImage oneImage z + (β/q) • logField)

private theorem base_ac (q β : ℝ) : insertedBase q β ≪ TwoCharge.reference q q := by
  apply Measure.AbsolutelyContinuous.rfl.prod
  unfold insertedConstant TwoCharge.constantLaw
  refine (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' ?_ ?_)
  · fun_prop
  · exact ae_of_all _ fun c => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

private theorem base_head (N M : ℕ) (q β : ℝ) :
    (insertedBase q β).map (TwoCharge.retained N M) =
    ((Gaussian.modes q 0).prod (Gaussian.modes q 0)).prod (insertedConstant q β) := by
  have hm := (measurable_firstModes N).prodMap (measurable_firstModes (2*M))
  have hfirst (k : ℕ) : (source q).map (firstModes k) = Gaussian.modes q 0 :=
    gaussian_prefix_law k q 0
  rw [insertedBase, TwoCharge.retained, ← Measure.map_prod_map _ _ hm measurable_id,
    ← Measure.map_prod_map _ _ (measurable_firstModes N) (measurable_firstModes (2*M)),
    Measure.map_id, hfirst, hfirst]

/-- The retained law of the actual full field with the logarithmic
singularities equals the finite Gaussian translation at every cutoff. -/
theorem inserted_field_law (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q) (β : ℝ) :
    (insertedField B q β).map (TwoCharge.retained N M ∘ coordinates B) = inserted N M q β := by
  have hr : Measurable (TwoCharge.retained N M) :=
    ((measurable_firstModes N).prodMap (measurable_firstModes (2*M))).prodMap measurable_id
  have ht : Measurable (translate (N := N) (M := M) q β) := by unfold translate; fun_prop
  have hd := TwoCharge.decode_realize_ae (probes B.e B.ortho)
    (bulk_summable B.e B.ortho) harmonic_summable hq hq
  rw [insertedField, Measure.map_map (hr.comp (measurable_coordinates B))
      ((TwoCharge.measurable_realize _ _ _).add measurable_const),
    inserted, ← base_head, Measure.map_map ht hr]
  apply Measure.map_congr
  filter_upwards [(base_ac q β).ae_le hd] with z hz
  change coordinates B (TwoCharge.realize (bulk B.e) harmonicImage oneImage z) = z at hz
  simp only [Function.comp_apply, coordinates_translate, hz]
  rfl

/-- Lemma 4.5 in disk coordinates. Both measures are projections of
infinite-dimensional laws. The insertion law uses a deterministic
logarithm and two centered Gaussian fields, with no conditioning. -/
theorem field_mark_factor (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((diskLaw B q q).map (TwoCharge.retained N M ∘ coordinates B)).withDensity
      (density B ζ q β) =
    (insertedField B q β).map (TwoCharge.retained N M ∘ coordinates B) := by
  rw [mark_factor B N M hq β hζ, inserted_field_law B N M hq β]

/-- The same change of measure at the level of the two Sobolev
projections and their additive constant. -/
theorem field_marked_projections (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((diskLaw B q q).withDensity
      (density B ζ q β ∘ (TwoCharge.retained N M ∘ coordinates B))).map (projections B N M) =
    (insertedField B q β).map (projections B N M) := by
  have hr : Measurable (TwoCharge.retained N M ∘ coordinates B) :=
    (((measurable_firstModes N).prodMap (measurable_firstModes (2*M))).prodMap
      measurable_id).comp (measurable_coordinates B)
  have hf : Measurable (finiteTriple B N M) := by unfold finiteTriple; fun_prop
  rw [marked_projections B N M hq β hζ, ← inserted_field_law B N M hq β, Measure.map_map hf hr]
  rfl

end
end DiskDet.DiskInsertions
