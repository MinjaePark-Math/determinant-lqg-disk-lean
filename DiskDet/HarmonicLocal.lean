import DiskDet.HarmonicParseval
import DiskDet.GaussianSeries
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Interior convergence for the random harmonic modes

The plane L² energy controls the power-series coefficients by a polynomial.
This gives an analytic series whose real part coincides with the harmonic
field, with locally uniform convergence throughout the disk.
-/

open Filter MeasureTheory Topology Metric InnerProductSpace
open scoped Real
noncomputable section
namespace DiskDet.HarmonicMass

local notation "Pstd" => Loops.coordinateLaw 1

/-- A subsequence converging in the plane L² norm suffices, by monotonicity
of the finite Parseval sums, to control the entire weighted series. -/
theorem weighted_ae :
    ∀ᵐ x : ℕ → ℝ ∂Pstd, Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2) := by
  obtain ⟨s,hs,h⟩ :=
    GaussianSeries.exists_subsequence_partial_ae planeMode plane_summable
  filter_upwards [h] with x hx
  have ht := hx.norm.pow 2
  simp only [norm_sum_sq] at ht
  simp only [planeMode_norm_sq, mode_mass]
  refine summable_of_sum_range_le (fun _ => by positivity) (fun n => ge_of_tendsto ht ?_)
  filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    (fun _ _ _ => by positivity)

private theorem mode_bound (j : ℕ) :
    Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) ≤
      ‖planeMode j‖ * (((j / 2 : ℕ) : ℝ) + 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, planeMode_norm_sq, mode_mass, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) (j / 2), Real.pi_gt_three]

private theorem summable_bound (A : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun j : ℕ => A * (((j / 2 : ℕ) : ℝ) + 2) * r ^ (j / 2 + 1)) := by
  have h : Summable (fun k : ℕ => A * ((k : ℝ) + 2) * r ^ (k+1)) := by
    have ht := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
    have hg := (summable_geometric_of_lt_one hr.le hr').mul_left 2
    convert ((ht.add hg).mul_right r).mul_left A using 1
    funext k
    simp only [pow_succ]
    ring
  apply Summable.even_add_odd
  · simpa using h
  · convert h using 1
    funext k
    rw [show (2*k+1)/2 = k by omega]

/-- Complex monomials whose real parts are the two real basis functions. -/
def term (x : ℕ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ((x j * Real.sqrt (2 / ((j / 2 + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    (if j % 2 = 0 then 1 else -Complex.I) * z ^ (j / 2 + 1)

theorem term_re (x : ℕ → ℝ) (j : ℕ) (z : ℂ) :
    (term x j z).re = x j * mode j z := by
  by_cases hj : j % 2 = 0 <;> simp [term, mode, hj, Complex.mul_re, mul_assoc]

variable {x : ℕ → ℝ}

private theorem term_le (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2))
    {r : ℝ} (j : ℕ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
    ‖term x j z‖ ≤ Real.sqrt (∑' j, x j ^ 2 * ‖planeMode j‖ ^ 2) *
      (((j / 2 : ℕ) : ℝ) + 2) * r ^ (j / 2 + 1) := by
  have h := hx.le_tsum j (fun _ _ => by positivity)
  have ht : |x j| * ‖planeMode j‖ ≤ Real.sqrt (∑' j, x j ^ 2 * ‖planeMode j‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by rwa [mul_pow, sq_abs])
  have he : ‖(if j % 2 = 0 then 1 else -Complex.I)‖ = 1 := by split <;> simp
  rw [term, norm_mul, norm_mul, norm_pow, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mem_ball, dist_zero_right] at hz
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mode_bound j) (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem term_locally (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    HasSumLocallyUniformlyOn (term x) (fun z => ∑' j, term x j z) (ball (0 : ℂ) 1) := by
  apply hasSumLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  obtain ⟨r,hz',hr⟩ := exists_between hz
  have h : z ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
  refine ⟨ball (0 : ℂ) r, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h),
    hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr ?_⟩
  rintro _ ⟨⟩
  exact tendstoUniformlyOn_tsum (summable_bound _ ((norm_nonneg _).trans_lt hz') hr)
    (term_le hx)

/-- Harmonic representative on the interior. -/
def field (x : ℕ → ℝ) (z : ℂ) := (∑' j, term x j z).re

theorem field_harmonic (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    HarmonicOnNhd (field x) (ball (0 : ℂ) 1) := by
  have hd : DifferentiableOn ℂ (fun z => ∑' j, term x j z) (ball (0 : ℂ) 1) :=
    SummableLocallyUniformlyOn.differentiableOn isOpen_ball
      (term_locally hx).summableLocallyUniformlyOn (fun j z _ => by unfold term; fun_prop)
  exact fun z hz => (hd.analyticOnNhd isOpen_ball z hz).harmonicAt_re

theorem field_locally (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    HasSumLocallyUniformlyOn (fun j z => x j * mode j z) (field x) (ball (0 : ℂ) 1) := by
  have h := hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (term_locally hx)
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨t,ht,h'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h ε hε z hz
  refine ⟨t,ht, ?_⟩
  filter_upwards [h'] with s hs
  intro w hw
  refine lt_of_le_of_lt ?_ (hs w hw)
  rw [Real.dist_eq, dist_eq_norm]
  simpa only [Complex.sub_re, Complex.re_sum, term_re, field] using
    Complex.abs_re_le_norm ((∑' j, term x j w) - ∑ j ∈ s, term x j w)

/-- The interior field is the same function, up to planar null sets, as
the limit of the area L² series, extended by zero outside the disk. -/
theorem field_plane (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    (⇑(∑' j, x j • planeMode j)) =ᵐ[volume] (ball (0 : ℂ) 1).indicator (field x) :=
  identify_series x (field x) (summable_series x hx).hasSum
    (fun _ hz => ((field_locally hx).hasSum hz).tendsto_sum_nat)

/-- The plane L²-valued Gaussian random variable constructed by mean-square
summation of the harmonic coordinates. -/
def planeGaussian : Lp Plane 2 Pstd :=
  ∑' j, Series.mode (GaussianSeries.coord j) (planeMode j)

/-- The actual Gaussian product law gives simultaneous local uniform
convergence, harmonicity and agreement with the mean-square realization. -/
theorem gaussian_field_ae :
    ∀ᵐ x ∂Pstd,
      TendstoLocallyUniformlyOn
        (fun n z => ∑ j ∈ Finset.range n, x j * mode j z) (field x) atTop (ball (0 : ℂ) 1) ∧
      HarmonicOnNhd (field x) (ball (0 : ℂ) 1) ∧
      HasSum (fun j => x j • planeMode j) (planeGaussian x) ∧
      (⇑(planeGaussian x)) =ᵐ[volume] (ball (0 : ℂ) 1).indicator (field x) := by
  obtain ⟨s,hs,h⟩ :=
    GaussianSeries.exists_subsequence_partial_ae planeMode plane_summable
  filter_upwards [weighted_ae, h] with x hx ht
  have he : planeGaussian x = ∑' j, x j • planeMode j :=
    tendsto_nhds_unique ht ((summable_series x hx).hasSum.tendsto_sum_nat.comp hs.tendsto_atTop)
  rw [he]
  exact ⟨(field_locally hx).tendstoLocallyUniformlyOn_finsetRange, field_harmonic hx,
    (summable_series x hx).hasSum, field_plane hx⟩

end DiskDet.HarmonicMass
