import DiskDet.DiskFields
import DiskDet.ModeChange
import DiskDet.HarmonicEnergy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The three insertions on the disk

The retained law has two finite Gaussian blocks and a free additive
constant. The inserted law translates the harmonic block by the projected
logarithm and changes the exponential measure of the constant. This file
computes their density ratio, including the field-independent factor.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Real
namespace DiskDet.DiskInsertions

open Sobolev Gaussian SequenceLaw ModeChange
noncomputable section

abbrev Cutoff (N M : ℕ) := Block N (2*M) × ℝ

variable {N M K : ℕ}

/-- The actual smooth field at the two cutoffs. -/
def sigma (B : SmoothBasis) (x : Cutoff N M) (z : ℂ) : ℝ :=
  (∑ i : Fin N, x.1.1 i * (B.e i.val).val z) + polynomial x.1.2 z + x.2

/-- All three marks, including the value of the additive constant. -/
def evaluations (B : SmoothBasis) (ζ : ℂ) (x : Cutoff N M) : ℝ :=
  sigma B x 1 + sigma B x ζ + sigma B x (ζ^2)

theorem sigma_boundary (B : SmoothBasis) (x : Cutoff N M) {z : ℂ} (hz : ‖z‖ = 1) :
    sigma B x z = polynomial x.1.2 z + x.2 := by
  have h (i : Fin N) : (B.e i.val).val z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hlt := mem_ball_zero_iff.mp (inside _ hs)
    exact hlt.ne hz
  simp [sigma, h]

theorem evaluations_eq (B : SmoothBasis) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (x : Cutoff N M) : evaluations B ζ x = marks ζ x.1.2 + 3*x.2 := by
  have h : ‖ζ‖ = 1 := hζ.norm'_eq_one (by decide)
  rw [evaluations, sigma_boundary B x (norm_one (α := ℂ)), sigma_boundary B x h,
    sigma_boundary B x (by rw [norm_pow, h, one_pow]), marks]
  ring

/-- The scalar measure without insertions, combined with two
independent centered Gaussian blocks. The scalar measure has infinite mass. -/
def original (N M : ℕ) (q : ℝ) : Measure (Cutoff N M) :=
  ((modes q 0).prod (modes q 0)).prod (TwoCharge.constantLaw q)

def insertedConstant (q β : ℝ) : Measure ℝ :=
  volume.withDensity (fun c => ENNReal.ofReal (Real.exp ((3 * speed q β - q^2) * c)))

/-- A deterministic translation of the harmonic coordinates only. -/
def translate (q β : ℝ) : Cutoff N M → Cutoff N M :=
  Prod.map (Prod.map id (fun x => x + center q β)) id

/-- The projected three-insertion law, defined by translation and a change
of the scalar intensity. No density comparison enters its definition. -/
def inserted (N M : ℕ) (q β : ℝ) : Measure (Cutoff N M) :=
  (((modes q 0).prod (modes q 0)).prod (insertedConstant q β)).map (translate q β)

def density (B : SmoothBasis) (ζ : ℂ) (q β : ℝ) (x : Cutoff N M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β^2 * energy (insertion (K := 2*M))) / 2) *
    Real.exp (speed q β * evaluations B ζ x))

local instance (q : ℝ) (x : Fin K → ℝ) : IsProbabilityMeasure (modes q x) := by
  unfold modes
  infer_instance

local instance (q β : ℝ) : SFinite (insertedConstant q β) := by
  unfold insertedConstant
  infer_instance

local instance (q : ℝ) : SFinite (TwoCharge.constantLaw q) := by
  unfold TwoCharge.constantLaw
  infer_instance

theorem translated_modes (q : ℝ) (a : Fin K → ℝ) :
    (modes q 0).map (fun x => x + a) = modes q a := by
  unfold modes
  rw [show (fun x : Fin K → ℝ => x + a) = (fun x i => x i + a i) from rfl,
    Measure.pi_map_pi (f := fun i : Fin K => fun x : ℝ => x + a i) (fun _ => by fun_prop)]
  simp [gaussianReal_map_add_const]

theorem inserted_eq (N M : ℕ) (q β : ℝ) :
    inserted N M q β =
      ((modes q 0).prod (modes q (center q β))).prod (insertedConstant q β) := by
  have ht : Measurable (fun x : Fin (2*M) → ℝ => x + center q β) := by fun_prop
  rw [inserted, translate, ← Measure.map_prod_map _ _ (measurable_id.prodMap ht) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id ht, Measure.map_id, Measure.map_id, translated_modes]

theorem original_eq (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q) :
    (diskLaw B q q).map (TwoCharge.retained N M ∘ coordinates B) = original N M q := by
  letI : IsProbabilityMeasure (source q) := by unfold source; infer_instance
  have hm := (measurable_firstModes N).prodMap (measurable_firstModes (2*M))
  have hfirst (k : ℕ) : (source q).map (firstModes k) = modes q 0 :=
    gaussian_prefix_law k q 0
  rw [TwoCharge.retained, ← Measure.map_map (hm.prodMap measurable_id) (measurable_coordinates B),
    coefficients_law B hq hq, TwoCharge.reference,
    ← Measure.map_prod_map _ _ hm measurable_id,
    ← Measure.map_prod_map _ _ (measurable_firstModes N) (measurable_firstModes (2*M)),
    Measure.map_id, hfirst, hfirst]
  rfl

theorem density_measurable (B : SmoothBasis) (ζ : ℂ) (q β : ℝ) :
    Measurable (density (N := N) (M := M) B ζ q β) := by
  unfold density evaluations sigma polynomial
  fun_prop

/-- The two changes of measure combine to give exactly the exponential
of the three evaluations times the finite Cameron–Martin constant. -/
theorem density_identity (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (original N M q).withDensity (density B ζ q β) = inserted N M q β := by
  let L := fun y : Fin (2*M) → ℝ => ENNReal.ofReal (likelihood q q 0 (center q β) y)
  have hL : Measurable L := by unfold L likelihood ratio; fun_prop
  have hc : Measurable (fun c => ENNReal.ofReal (Real.exp (-(q^2)*c))) := by fun_prop
  have hd : Measurable (fun c => ENNReal.ofReal (Real.exp ((3 * speed q β - q^2) * c))) :=
    by fun_prop
  rw [original, TwoCharge.constantLaw, prod_withDensity_right hc, ← withDensity_mul _
      (by fun_prop) (density_measurable B ζ q β),
    inserted_eq, insertedConstant, ← weighted_modes hq hq (0 : Fin (2*M) → ℝ) (center q β),
    prod_withDensity_right hL, prod_withDensity (by exact hL.comp measurable_snd) hd]
  congr 1
  funext x
  have hpos : 0 ≤ likelihood q q 0 (center q β) x.1.2 := by
    rw [likelihood_formula]
    positivity
  simp only [Pi.mul_apply, L, density, evaluations_eq B hζ]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hpos,
    ModeChange.mark_factor hζ hq]
  rw [mul_comm (Real.exp (-(q^2) * x.2))]

/-- The degree-M truncation of the logarithmic insertion
`-log |1 - z^3|`, including exactly the positive multiples of three. -/
def logCut (M : ℕ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (M / 3), 1 / ((k : ℝ)+1) * (z^(3*(k+1))).re

private def term (z : ℂ) (j : ℕ) : ℝ :=
  if j % 2 = 0 ∧ 3 ∣ j/2+1 then 3 / ((j/2 + 1 : ℕ) : ℝ) * (z^(j/2+1)).re else 0

private theorem sum_term (M : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range (2*M), term z j) = logCut M z := by
  induction M with
  | zero => simp [logCut]
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : term z (2*M+1) = 0 := by
      unfold term
      rw [if_neg (by omega)]
    have heven : 2*M / 2 = M := by omega
    rw [hodd, add_zero, term, heven]
    by_cases h : 3 ∣ M+1
    · have he : M+1 = 3*(M/3+1) := by omega
      rw [if_pos ⟨by omega, h⟩, he, logCut, logCut,
        show 3 * (M/3+1) / 3 = M/3+1 by omega, Finset.sum_range_succ]
      push_cast
      field_simp
    · rw [if_neg (fun hn => h hn.2), add_zero, logCut, logCut,
        show (M+1)/3 = M/3 by omega]

theorem insertion_eq (M : ℕ) (z : ℂ) :
    polynomial (insertion (K := 2*M)) z = logCut M z := by
  rw [insertion_polynomial, ← sum_term, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The translation in the inserted measure adds precisely `β S_M / q` to
the smooth field, including at the three boundary marks. -/
theorem sigma_translate (B : SmoothBasis) (x : Cutoff N M) (q β : ℝ) (z : ℂ) :
    sigma B (translate q β x) z = sigma B x z + β / q * logCut M z := by
  have hp : polynomial (x.1.2 + center q β) z =
      polynomial x.1.2 z + β / q * logCut M z := by
    rw [← insertion_eq]
    simp only [polynomial, Pi.add_apply, center, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [show translate q β x = ((x.1.1, x.1.2 + center q β), x.2) from rfl]
  simp only [sigma, hp]
  ring

/-- The three singularities give the logarithm in the manuscript. -/
theorem three_logs {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hz : ‖z‖ < 1) :
    -Real.log ‖z-1‖ - Real.log ‖z-ζ‖ - Real.log ‖z-ζ^2‖ =
      -Real.log ‖1-z^3‖ := by
  have hζ' : ‖ζ‖ = 1 := hζ.norm'_eq_one (by decide)
  have hne (w : ℂ) (hw : ‖w‖ = 1) : ‖z-w‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hz.ne (h ▸ hw)))
  have h₁ := hne 1 norm_one
  have h₂ := hne ζ hζ'
  have h₃ := hne (ζ^2) (by rw [norm_pow,hζ',one_pow])
  have hg : 1 + ζ + ζ^2 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
  have hm : (z-1)*(z-ζ)*(z-ζ^2) = z^3-1 := by
    linear_combination (-z^2+z) * hg + (z-1) * hζ.pow_eq_one
  rw [norm_sub_rev (1 : ℂ), ← hm, norm_mul, norm_mul,
    Real.log_mul (mul_ne_zero h₁ h₂) h₃, Real.log_mul h₁ h₂]
  ring

open Filter Topology

/-- The deterministic finite shifts are genuine partial sums of the
three-point logarithm at every point of the open unit disk. -/
theorem logCut_tendsto {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M => logCut M z) atTop (𝓝 (-Real.log ‖1-z^3‖)) := by
  have hz' : ‖z^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz')
  simp only [Complex.neg_re, Complex.log_re, Complex.div_natCast_re] at h
  have h' : HasSum (fun k : ℕ => 1 / ((k : ℝ)+1) * (z^(3*(k+1))).re)
      (-Real.log ‖1-z^3‖) := by
    convert (hasSum_nat_add_iff' 1).mpr h using 1
    · funext k
      rw [pow_mul, Nat.cast_add, Nat.cast_one]
      ring
    · simp
  have ht : Tendsto (fun M : ℕ => M / 3) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (3*n)] with M hM
    omega
  exact h'.tendsto_sum_nat.comp ht

private def extend (x : Fin K → ℝ) (n : ℕ) := if h : n < K then x ⟨n,h⟩ else 0

private theorem poly_eq (x : Fin K → ℝ) :
    polynomial x = HarmonicEnergy.polynomial (Finset.range K) (extend x) := by
  funext z
  rw [HarmonicEnergy.polynomial, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [extend, dif_pos i.isLt]; rfl

/-- The mark pairing in the actual Dirichlet integral on the disk. -/
theorem mark_pairing {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (x : Fin (2*M) → ℝ) :
    (2*π)⁻¹ * (∫ z in ball (0 : ℂ) 1,
      fderiv ℝ (logCut M) z 1 * fderiv ℝ (polynomial x) z 1 +
      fderiv ℝ (logCut M) z Complex.I * fderiv ℝ (polynomial x) z Complex.I) =
      marks ζ x / 2 := by
  rw [← funext (insertion_eq M), poly_eq, poly_eq, HarmonicEnergy.polynomial_pairing,
    ← ModeChange.mark_pairing hζ x, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    rw [extend, extend, dif_pos i.isLt, dif_pos i.isLt, mul_comm]

/-- Lemma 4.5. At every cutoff, the law of the retained triple obtained
from the unrestricted disk field is tilted by the three marked values.
The equality is exact for the stated choice of scalar intensities. -/
theorem mark_factor (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((diskLaw B q q).map (TwoCharge.retained N M ∘ coordinates B)).withDensity
      (density B ζ q β) = inserted N M q β := by
  rw [original_eq B N M hq, density_identity B N M hq β hζ]

/-- Equivalently, weight the original law on the Sobolev space, then
project to the two actual fields and their real additive constant. -/
theorem marked_projections (B : SmoothBasis) (N M : ℕ) {q : ℝ} (hq : 0 < q)
    (β : ℝ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((diskLaw B q q).withDensity
      (density B ζ q β ∘ (TwoCharge.retained N M ∘ coordinates B))).map (projections B N M) =
    (inserted N M q β).map (finiteTriple B N M) := by
  have hr : Measurable (TwoCharge.retained N M ∘ coordinates B) :=
    (((measurable_firstModes N).prodMap (measurable_firstModes (2*M))).prodMap
      measurable_id).comp (measurable_coordinates B)
  have hf : Measurable (finiteTriple B N M) := by unfold finiteTriple; fun_prop
  rw [projections, ← Measure.map_map hf hr, ← map_density_comp _ hr
    (density_measurable B ζ q β), mark_factor B N M hq β hζ]

end
end DiskDet.DiskInsertions
