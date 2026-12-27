import DiskDet.HarmonicCovariance
import DiskDet.UniformEmbedding
import DiskDet.ChartLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! ## RadialSecondMoment -/
section
/-!
# Mean-square construction of radial circle masses

This file concerns equation (chaos) and the support argument of Lemma
(boundary-chaos) in Minjae Park, *Determinant weighting of a Liouville
quantum disk*. It uses the harmonic field on the standard Gaussian product
space and the paper's radial density. The probability measure mCircle is
the pushforward of normalized Lebesgue measure over one period.

* radial_moment computes the expectation of the product at two radii.
* mixed_limit gives convergence of second moments for finite-energy measures.
* circle_energy proves the integrability condition when a² < 2.
* radial_mean_square gives the common nonnegative limit on each fixed set.
* positive_set_limit gives strict positivity almost surely if the set
  has positive arclength. The proof removes finite modes and uses zero-one.

* setMass_hasSum proves countable additivity in L². simultaneous_positive
  gives one probability-one event for each countable family of positive sets.

This is a recovery checkpoint for the v3 sources and Lean 4.24.0.
It gives individual set masses, with a null set allowed to depend on the
set. Constructing a common random measure, identifying it with normalized
GFF boundary length, and treating the rest of the subcritical interval
and criticality require further work.
-/

/-! Mixed radial moments for the actual random harmonic series in (chaos).
The logarithmic times are fixed by the radii, including at the origin. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace DiskDet.RadialPairMoment
open HarmonicMass HarmonicKernel UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1

theorem kernel_symm (z w : ℂ) : K w z = K z w := by
  unfold K
  rw [← Complex.norm_conj (1 - w * conj z)]
  simp [mul_comm]

private theorem sum_law {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (Pstd).map (fun x => field x z + field x w) =
      gaussianReal 0 (K z z + K z w + (K z w + K w w)).toNNReal ∧
    0 ≤ K z z + K z w + (K z w + K w w) := by
  let p : Bool → ℂ := fun b => if b then z else w
  have hp : ∀ i ∈ (Finset.univ : Finset Bool), ‖p i‖ < 1 := by
    intro i _
    cases i <;> simp [p, hz, hw]
  have law := field_linear_gaussian Finset.univ (fun _ => 1) p hp
  have var := linear_variance Finset.univ (fun _ => 1) p hp
  have pos := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (0 : ℝ)))
    var.tendsto_sum_nat (fun n => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  constructor
  · simpa [p, Fintype.sum_bool, kernel_symm z w] using law
  · simpa [p, Fintype.sum_bool, kernel_symm z w] using pos

/-- No independence is imposed on the two evaluations. -/
theorem pair_moment {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (a : ℝ) :
    (∫ x, weight a (K z z / 2) (field x z) *
      weight a (K w w / 2) (field x w) ∂Pstd) = Real.exp (a ^ 2 / 4 * K z w) := by
  obtain ⟨law, pos⟩ := sum_law hz hw
  have h := mgf_gaussianReal law (t := a / 2)
  rw [Real.coe_toNNReal _ pos] at h
  calc
    _ = mgf (fun x => field x z + field x w) Pstd (a / 2) /
        Real.exp (a ^ 2 * (K z z + K w w) / 8) := by
      unfold mgf
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      simp only [weight, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    _ = _ := by rw [h, ← Real.exp_sub]; congr 1; ring

def density (a r : ℝ) (z : Boundary) (x : ℕ → ℝ) : ℝ :=
  weight a (-Real.log (1 - r^2)) (field x (r * z.val))

theorem radial_norm {r : ℝ} (hr : 0 ≤ r) (z : Boundary) : ‖(r : ℂ) * z.val‖ = r := by
  rw [norm_mul, z.property, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

theorem chord (r t : ℝ) (z w : Boundary) :
    ‖1 - (r : ℂ) * z.val * conj ((t : ℂ) * w.val)‖ =
    ‖w.val - ((r*t : ℝ) : ℂ) * z.val‖ := by
  have e : conj w.val * w.val = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, w.property]
    norm_num
  rw [show ∀ u : ℂ, ‖u‖ = ‖u * w.val‖ from fun u => by rw [norm_mul, w.property, mul_one]]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  linear_combination - (r : ℂ) * t * z.val * e

theorem radial_moment {r t : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (a : ℝ) (z w : Boundary) :
    (∫ x, density a r z x * density a t w x ∂Pstd) =
      Real.exp (-(a^2 / 2) * Real.log ‖w.val - ((r*t : ℝ) : ℂ) * z.val‖) := by
  have hz := (radial_norm hr z).trans_lt hr'
  have hw := (radial_norm ht w).trans_lt ht'
  have h := pair_moment hz hw a
  rw [diagonal hz, diagonal hw, radial_norm hr z, radial_norm ht w,
    show ∀ u : ℝ, -2 * u / 2 = -u by intro; ring,
    show ∀ u : ℝ, -2 * u / 2 = -u by intro; ring, K, chord] at h
  unfold density
  rw [h]
  congr 1
  ring

/-- Uniform domination by a constant times the boundary Riesz kernel. -/
theorem chord_bound {u : ℝ} (hu : 0 ≤ u) (z w : Boundary) :
    ‖w.val - z.val‖ / 2 ≤ ‖w.val - (u : ℂ) * z.val‖ := by
  have hd : ‖(u : ℂ) * z.val - z.val‖ ≤ ‖w.val - (u : ℂ) * z.val‖ := by
    have h := abs_norm_sub_norm_le w.val ((u : ℂ) * z.val)
    rw [w.property, radial_norm hu] at h
    rw [← sub_one_mul, norm_mul, z.property, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h
  linarith [norm_sub_le_norm_sub_add_norm_sub w.val ((u : ℂ) * z.val) z.val]

def kernel (a u : ℝ) (p : Boundary × Boundary) : ℝ :=
  Real.exp (-(a^2 / 2) * Real.log ‖p.2.val - (u : ℂ) * p.1.val‖)

theorem dominated (a : ℝ) {u : ℝ} (hu : 0 ≤ u) (p : Boundary × Boundary)
    (hne : p.2 ≠ p.1) :
    ‖kernel a u p‖ ≤ Real.exp (a^2 / 2 * Real.log 2) * kernel a 1 p := by
  have hp : 0 < ‖p.2.val - p.1.val‖ := norm_sub_pos_iff.mpr (mt Subtype.ext hne)
  unfold kernel
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.ofReal_one, one_mul,
    ← Real.exp_add, Real.exp_le_exp]
  have h := Real.log_le_log (half_pos hp) (chord_bound hu p.1 p.2)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]

theorem kernel_limit (a : ℝ) (p : Boundary × Boundary) (hne : p.2 ≠ p.1) :
    ContinuousAt (fun u => kernel a u p) 1 := by
  have hn : ‖p.2.val - ((1 : ℝ) : ℂ) * p.1.val‖ ≠ 0 := by
    simpa [sub_eq_zero] using (show p.2.val ≠ p.1.val from mt Subtype.ext hne)
  unfold kernel
  fun_prop (disch := exact hn)

end DiskDet.RadialPairMoment
end

/-! A second-moment construction for the radial approximations in (chaos).
The reference measure is atomless and has finite Riesz energy. This argument
does not extend to the entire subcritical interval or to critical chaos. -/
open MeasureTheory Filter Topology
noncomputable section
namespace DiskDet.RadialPairMoment
open HarmonicMass UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
set_option maxHeartbeats 600000

/-- A jointly Borel version obtained by the project's coordinate readout. -/
def approx (a r : ℝ) (z : B) (x : Ω) : ℝ :=
  weight a (-Real.log (1 - r^2))
    (Readout.field id (fun j => mode j (r * z.val)) x)

theorem measurable_approx (a r : ℝ) :
    Measurable (fun p : B × Ω => approx a r p.1 p.2) := by
  have hm : Measurable (fun p : B × Ω =>
      Readout.field id (fun j => mode j (r * p.1.val)) p.2) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro n
    apply Continuous.stronglyMeasurable
    apply continuous_finset_sum
    intro j _
    exact (continuous_apply j |>.comp continuous_snd).smul
      ((continuous_mode j).comp (by fun_prop : Continuous (fun p : B × Ω => (r : ℂ) * p.1.val)))
  exact ((measurable_const.mul hm).sub measurable_const).exp

theorem approx_eq (a r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᵐ x ∂Pstd, ∀ z, approx a r z x = density a r z x := by
  filter_upwards [weighted_ae] with x hx z
  have h := (field_locally hx).hasSum (mem_ball_zero_iff.mpr ((radial_norm hr z).trans_lt hr'))
  exact congrArg (weight a (-Real.log (1 - r^2))) h.tendsto_sum_nat.limUnder_eq

variable (μ : Measure B) [IsFiniteMeasure μ] [NoAtoms μ]
def mass (a r : ℝ) (x : Ω) := ∫ z, approx a r z x ∂μ

theorem offDiagonal : ∀ᵐ p ∂μ.prod μ, p.2 ≠ p.1 := by
  letI : SecondCountableTopology B :=
    (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
  apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_snd continuous_fst).measurableSet.compl).2
  exact ae_of_all _ fun x => by rw [ae_iff]; simp

theorem measurable_kernel (a u : ℝ) : Measurable (kernel a u) := by
  unfold kernel
  fun_prop

variable {a r t : ℝ}

theorem integrable_kernel (hen : Integrable (kernel a 1) (μ.prod μ)) (hr : 0 ≤ r) :
    Integrable (kernel a r) (μ.prod μ) := by
  apply (hen.const_mul (Real.exp (a^2 / 2 * Real.log 2))).mono'
    (measurable_kernel a r).aestronglyMeasurable
  filter_upwards [offDiagonal μ] with p hp
  exact dominated a hr p hp

theorem mixed_mass (hen : Integrable (kernel a 1) (μ.prod μ))
    (hr : 0 ≤ r) (hr' : r < 1) (ht : 0 ≤ t) (ht' : t < 1) :
    Integrable (fun x => mass μ a r x * mass μ a t x) Pstd ∧
    (∫ x, mass μ a r x * mass μ a t x ∂Pstd) = ∫ p, kernel a (r*t) p ∂μ.prod μ := by
  let F := fun (p : B × B) (x : Ω) => approx a r p.1 x * approx a t p.2 x
  have he : ∀ p, (∫ x, F p x ∂Pstd) = kernel a (r*t) p := by
    intro p
    refine Eq.trans ?_ (radial_moment hr hr' ht ht' a p.1 p.2)
    apply integral_congr_ae
    filter_upwards [approx_eq a r hr hr', approx_eq a t ht ht'] with x hx hy
    exact congrArg₂ (· * ·) (hx p.1) (hy p.2)
  have hf : Measurable (fun q : (B × B) × Ω => (q.1.1, q.2)) := by fun_prop
  have hg : Measurable (fun q : (B × B) × Ω => (q.1.2, q.2)) := by fun_prop
  have hm : Measurable (Function.uncurry F) := by
    have h := ((measurable_approx a r).comp hf).mul ((measurable_approx a t).comp hg)
    simp only [Function.comp_def] at h
    exact h
  have hint : Integrable (Function.uncurry F) ((μ.prod μ).prod Pstd) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun p => by
        by_contra h
        have hz : (∫ x, F p x ∂Pstd) = 0 := integral_undef h
        rw [he] at hz
        exact (Real.exp_ne_zero _) hz
    · have hn : ∀ p x, ‖F p x‖ = F p x := fun p x =>
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      simp only [Function.uncurry_apply_pair, hn, he]
      exact integrable_kernel μ hen (mul_nonneg hr ht)
  have hp : ∀ x, (∫ p, F p x ∂μ.prod μ) = mass μ a r x * mass μ a t x :=
    fun x => integral_prod_mul (fun z => approx a r z x) (fun z => approx a t z x)
  constructor
  · exact hint.integral_prod_right.congr (ae_of_all _ hp)
  · refine (integral_congr_ae (ae_of_all _ fun x => (hp x).symm)).trans ?_
    exact (integral_integral_swap (f := F) hint).symm.trans (integral_congr_ae (ae_of_all _ he))

theorem mixed_limit (hen : Integrable (kernel a 1) (μ.prod μ))
    {u v : ℕ → ℝ} (hu : ∀ n, u n ∈ Set.Ico (0 : ℝ) 1)
    (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, mass μ a (u n) x * mass μ a (v n) x ∂Pstd) atTop
      (𝓝 (∫ p, kernel a 1 p ∂μ.prod μ)) := by
  simp_rw [fun n => (mixed_mass μ hen (hu n).1 (hu n).2 (hv n).1 (hv n).2).2]
  apply tendsto_integral_of_dominated_convergence
    (fun p => Real.exp (a^2 / 2 * Real.log 2) * kernel a 1 p)
    (fun n => (measurable_kernel _ _).aestronglyMeasurable) (hen.const_mul _)
  · intro n
    filter_upwards [offDiagonal μ] with p hp
    exact dominated a (mul_nonneg (hu n).1 (hv n).1) p hp
  · filter_upwards [offDiagonal μ] with p hp
    exact (kernel_limit a p hp).tendsto.comp (by simpa using lu.mul lv :
      Tendsto (fun n => u n * v n) atTop (𝓝 1))

end DiskDet.RadialPairMoment
end

/-! Strong convergence of radial integrals, independent of the choice of radii. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
variable (μ : Measure B) [IsFiniteMeasure μ] [NoAtoms μ] {a : ℝ}
variable (hen : Integrable (kernel a 1) (μ.prod μ))
include hen

theorem mem_two {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : MemLp (mass μ a r) 2 Pstd := by
  have hm : StronglyMeasurable (mass μ a r) :=
    (measurable_approx a r).stronglyMeasurable.integral_prod_left'
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simpa only [sq] using (mixed_mass μ hen hr.1 hr.2 hr.1 hr.2).1

def massL2 (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) : Lp ℝ 2 Pstd :=
  (mem_two μ hen hr).toLp (mass μ a r)

theorem inner_mass {r t : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ⟪massL2 μ hen r hr, massL2 μ hen t ht⟫_ℝ =
    ∫ x, mass μ a r x * mass μ a t x ∂Pstd := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem_two μ hen hr).coeFn_toLp, (mem_two μ hen ht).coeFn_toLp] with x hx hy
  unfold massL2
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

theorem dist_limit {u v : ℕ → ℝ} (hu : ∀ n, u n ∈ Set.Ico (0 : ℝ) 1)
    (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1)
    (lu : Tendsto u atTop (𝓝 1)) (lv : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => dist (massL2 μ hen (u n) (hu n)) (massL2 μ hen (v n) (hv n)))
      atTop (𝓝 0) := by
  have h := (((mixed_limit μ hen hu hu lu lu).sub (mixed_limit μ hen hu hv lu lv)).sub
    (mixed_limit μ hen hv hu lv lu)).add (mixed_limit μ hen hv hv lv lv)
  have h2 : Tendsto (fun n => ‖massL2 μ hen (u n) (hu n) - massL2 μ hen (v n) (hv n)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self, inner_mass]
    simpa only [sub_self, zero_sub, neg_add_cancel] using h
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h2.sqrt

omit [IsFiniteMeasure μ] [NoAtoms μ] hen in
theorem radii_exist :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Set.Ico (0 : ℝ) 1) ∧ Tendsto u atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hu : ∀ n, u n ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    unfold u
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by simp) (by positivity)),
      sub_lt_self _ (by positivity)⟩
  have lu : Tendsto u atTop (𝓝 1) := by
    simpa [u] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨u,hu,lu⟩

/-- A single random variable works for every sequence tending to the boundary. -/
theorem exists_common_limit :
    ∃ Y : Lp ℝ 2 Pstd, ∀ (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1),
      Tendsto v atTop (𝓝 1) →
      Tendsto (fun n => massL2 μ hen (v n) (hv n)) atTop (𝓝 Y) := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  have hc : CauchySeq (fun n => massL2 μ hen (u n) (hu n)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq, tendsto_iff_seq_tendsto]
    intro s hs
    exact dist_limit μ hen (fun n => hu (s n).1) (fun n => hu (s n).2)
      (lu.comp (tendsto_fst.comp hs)) (lu.comp (tendsto_snd.comp hs))
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Y, fun v hv lv => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hY ⊢
  have h := (dist_limit μ hen hv hu lv lu).add hY
  rw [zero_add] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (massL2 μ hen (u n) (hu n)) _) h

end DiskDet.RadialPairMoment
end

/-! Finite energy of normalized arclength in the second-moment range. -/
open MeasureTheory Real Filter Topology
open scoped ENNReal
noncomputable section
namespace DiskDet.RadialPairMoment
local notation "B" => UniformEmbedding.Boundary
set_option maxHeartbeats 450000

def point (s : ℝ) : B :=
  ⟨Complex.exp (s * Complex.I), Complex.norm_exp_ofReal_mul_I s⟩

theorem measurable_point : Measurable point := by
  unfold point
  fun_prop

def arc : Measure B := (volume.restrict (Set.Ioc (-π) π)).map point

instance arc_finite : IsFiniteMeasure arc := by unfold arc; infer_instance

instance arc_diffuse : NoAtoms arc := by
  constructor
  intro z
  rw [arc, Measure.map_apply measurable_point (measurableSet_singleton _)]
  apply Set.Countable.measure_zero
  apply ((Set.countable_singleton z.val).preimage_circleMap 0 (one_ne_zero : (1 : ℝ) ≠ 0)).mono
  intro x hx
  have he : point x = z := hx
  simpa [circleMap, point] using congrArg Subtype.val he

def angular (a x : ℝ) := Real.exp (-(a^2/2) * Real.log ‖(point x).val - 1‖)

theorem chord_sq (x : ℝ) : ‖(point x).val - 1‖ ^ 2 = 2 - 2 * cos x := by
  have h := Complex.sq_norm_sub_sq_re ((point x).val - 1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    point, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h ⊢
  linarith [sin_sq_add_cos_sq x]

theorem angular_even (a x : ℝ) : angular a (-x) = angular a x := by
  have h : ‖(point (-x)).val - 1‖ = ‖(point x).val - 1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [chord_sq, chord_sq, cos_neg]
  unfold angular
  rw [h]

theorem angular_periodic (a : ℝ) : Function.Periodic (angular a) (2*π) := by
  intro x
  have he : (point (x + 2 * π)).val = (point x).val := by
    simpa [circleMap, point] using periodic_circleMap 0 1 x
  simp only [angular, he]

theorem angular_integrable {a : ℝ} (ha : a^2 < 2) :
    IntervalIntegrable (angular a) volume (-π) π := by
  have hh : IntervalIntegrable (angular a) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
      (r := -(a^2/2)) (by linarith)).const_mul ((2/π : ℝ) ^ (-(a^2/2)))
    apply h.1.mono' (by unfold angular point; exact Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 := hx.1
    have hxp := hx.2
    have hc : 2 / π * x ≤ ‖(point x).val - 1‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [chord_sq, mul_pow, div_pow]
      linear_combination 2 * cos_le_one_sub_mul_cos_sq (by rwa [abs_of_pos hx0] : |x| ≤ π)
    have hp : 0 < 2 / π * x := by positivity
    have hpow := Real.rpow_le_rpow_of_nonpos hp hc (neg_nonpos.mpr
      (show 0 ≤ a^2/2 by positivity))
    rw [Real.mul_rpow (by positivity) hx0.le, Real.rpow_def_of_pos (hp.trans_le hc),
      mul_comm (Real.log _)] at hpow
    rw [Real.norm_of_nonneg (show 0 ≤ angular a x from (Real.exp_pos _).le)]
    exact hpow
  have hh' := ((IntervalIntegrable.iff_comp_neg (by finiteness)).mp hh).symm
  simp only [angular_even, neg_zero] at hh'
  exact hh'.trans hh

theorem angular_shift (a : ℝ) (z : B) (x : ℝ) :
    kernel a 1 (z, point x) = angular a (x - z.val.arg) := by
  have ez : (point z.val.arg).val = z.val := by
    simpa [point, z.property] using Complex.norm_mul_exp_arg_mul_I z.val
  have e : ((point (x - z.val.arg)).val - 1) * z.val = (point x).val - z.val := by
    rw [sub_mul, one_mul]
    congr 1
    calc
      _ = (point (x - z.val.arg)).val * (point z.val.arg).val := by rw [ez]
      _ = _ := by simp [point, ← Complex.exp_add, ← add_mul]
  have h := congrArg norm e
  rw [norm_mul, z.property, mul_one] at h
  simp [kernel, angular, h]

theorem arc_energy {a : ℝ} (ha : a^2 < 2) : Integrable (kernel a 1) (arc.prod arc) := by
  have hi : IntervalIntegrable (angular a) volume (-π) (-π + 2 * π) := by
    rw [show -π + 2 * π = π by ring]
    exact angular_integrable ha
  have hp := angular_periodic a
  have hle : -π ≤ π := by linarith [pi_pos]
  have hm (z : B) : Measurable (fun w => kernel a 1 (z,w)) :=
    (measurable_kernel a 1).comp (measurable_const.prodMk measurable_id)
  apply (integrable_prod_iff (measurable_kernel a 1).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    rw [arc, integrable_map_measure (hm z).aestronglyMeasurable measurable_point.aemeasurable]
    simp only [Function.comp_def, angular_shift]
    have h := (hp.intervalIntegrable (by positivity) (by finiteness) hi
      (-π - z.val.arg) (π - z.val.arg)).comp_sub_right z.val.arg
    rw [sub_add_cancel, sub_add_cancel, intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at h
    exact h
  · refine (integrable_const (μ := arc) (∫ x in -π..π, angular a x)).congr ?_
    filter_upwards with z
    have hn (w : B) : ‖kernel a 1 (z,w)‖ = kernel a 1 (z,w) :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [hn]
    rw [arc, integral_map measurable_point.aemeasurable (hm z).aestronglyMeasurable]
    simp only [angular_shift]
    rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_sub_right]
    simpa only [show -π + 2*π = π by ring, show -π - z.val.arg + 2*π = π - z.val.arg by ring]
      using hp.intervalIntegral_add_eq (-π) (-π - z.val.arg)

/-- Normalized arclength m in equation (chaos). -/
def mCircle : Measure B := (ENNReal.ofReal (2*π))⁻¹ • arc

instance mCircle_prob : IsProbabilityMeasure mCircle := by
  constructor
  rw [mCircle, Measure.smul_apply, smul_eq_mul, arc, Measure.map_apply measurable_point
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, show π - -π = 2*π by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

instance mCircle_diffuse : NoAtoms mCircle := by
  constructor
  intro z
  rw [mCircle, Measure.smul_apply, measure_singleton, smul_zero]

theorem circle_energy {a : ℝ} (ha : a^2 < 2) :
    Integrable (kernel a 1) (mCircle.prod mCircle) := by
  have hc : (ENNReal.ofReal (2*π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [mCircle, Measure.prod_smul_left, Measure.prod_smul_right]
  exact ((arc_energy ha).smul_measure hc).smul_measure hc

/-- Convergence in mean square for the actual circle and Gaussian harmonic field. -/
theorem normalized_circle_limit {a : ℝ} (ha : a^2 < 2) :
    ∃ Y : Lp ℝ 2 (Loops.coordinateLaw 1), ∀ (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1),
      Tendsto v atTop (𝓝 1) →
      Tendsto (fun n => massL2 mCircle (circle_energy ha) (v n) (hv n)) atTop (𝓝 Y) :=
  exists_common_limit mCircle (circle_energy ha)

end DiskDet.RadialPairMoment
end

/-! Convergence and moments on each fixed Borel set. No joint claim about
uncountably many sets is needed or made here. -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.RadialPairMoment
open HarmonicMass UniformEmbedding HarmonicKernel
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
variable {a r : ℝ}

theorem mean_approx (a : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (z : B) :
    (∫ x, approx a r z x ∂Pstd) = 1 := by
  have hpos : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  have hs : 0 ≤ -Real.log (1-r^2) :=
    neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith [sq_nonneg r]))
  have hz := (radial_norm hr.1 z).trans_lt hr.2
  have law := field_gaussian hz
  rw [diagonal hz, radial_norm hr.1 z, neg_mul, ← mul_neg] at law
  have hm : Measurable (approx a r z) :=
    by
      have hh := (measurable_approx a r).comp (show Measurable (fun x : ℕ → ℝ => (z,x)) by fun_prop)
      simp only [Function.comp_def] at hh
      exact hh
  have hn : ∀ x, 0 ≤ approx a r z x := fun x => (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn)
    hm.aestronglyMeasurable]
  have hl : (∫⁻ x, ENNReal.ofReal (approx a r z x) ∂Pstd) = 1 := by
    refine Eq.trans (lintegral_congr_ae ?_) (mean_weight hs law a)
    filter_upwards [approx_eq a r hr.1 hr.2] with x hx
    exact congrArg ENNReal.ofReal (hx z)
  rw [hl, ENNReal.toReal_one]

theorem integrable_approx (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (Function.uncurry (approx a r)) (μ.prod Pstd) := by
  apply (integrable_prod_iff (measurable_approx a r).aestronglyMeasurable).2
  constructor
  · filter_upwards with z
    by_contra h
    exact one_ne_zero ((mean_approx a hr z).symm.trans (integral_undef h))
  · have he (z : B) : (∫ x, ‖approx a r z x‖ ∂Pstd) = 1 := by
      simp_rw [fun x => Real.norm_of_nonneg (show 0 ≤ approx a r z x from (Real.exp_pos _).le)]
      exact mean_approx a hr z
    simp only [he]
    exact integrable_const _

theorem mean_mass (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∫ x, mass μ a r x ∂Pstd) = μ.real Set.univ := by
  have hi := integrable_approx μ a hr
  unfold mass
  rw [← integral_integral_swap (f := approx a r) hi]
  simp_rw [mean_approx a hr, integral_const, smul_eq_mul, mul_one]

theorem inner_mean (Y : Lp ℝ 2 Pstd) :
    ⟪Y, Lp.const 2 Pstd (1 : ℝ)⟫_ℝ = ∫ x, Y x ∂Pstd := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 Pstd (1 : ℝ)] with x hx
  simp [RCLike.inner_apply]

theorem restricted_energy (ha : a^2 < 2) (s : Set B) :
    Integrable (kernel a 1) ((mCircle.restrict s).prod (mCircle.restrict s)) := by
  rw [Measure.prod_restrict]
  exact (circle_energy ha).restrict

/-- For every fixed Borel set, the common limit has the correct mean
and exact second moment, with no chaos convergence hypothesis. -/
theorem set_limit (ha : a^2 < 2) (s : Set B) :
    ∃ Y : Lp ℝ 2 Pstd, (∫ x, Y x ∂Pstd) = mCircle.real s ∧
      ‖Y‖ ^ 2 = (∫ p in s ×ˢ s, kernel a 1 p ∂mCircle.prod mCircle) ∧
      ∀ (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Set.Ico (0 : ℝ) 1),
      Tendsto v atTop (𝓝 1) →
      Tendsto (fun n => massL2 (mCircle.restrict s) (restricted_energy ha s) (v n) (hv n))
        atTop (𝓝 Y) := by
  let μ := mCircle.restrict s
  have hen := restricted_energy ha s
  obtain ⟨Y, hY⟩ := exists_common_limit μ hen
  refine ⟨Y, ?_, ?_, hY⟩
  all_goals
    obtain ⟨u,hu,lu⟩ := radii_exist
    have hy := hY u hu lu
  · have h := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Lp.const 2 Pstd (1 : ℝ)))
    have hmean (n : ℕ) :
        ⟪massL2 μ hen (u n) (hu n), Lp.const 2 Pstd (1 : ℝ)⟫_ℝ = mCircle.real s := by
      rw [inner_mean]
      refine (integral_congr_ae (mem_two μ hen (hu n)).coeFn_toLp).trans ?_
      rw [mean_mass μ a (hu n)]
      simp [μ, Measure.real, Measure.restrict_apply]
    rw [← inner_mean]
    exact tendsto_nhds_unique h (by simp_rw [hmean]; exact tendsto_const_nhds)
  · have h := hy.inner (𝕜 := ℝ) hy
    simp_rw [inner_mass, real_inner_self_eq_norm_sq] at h
    have he := tendsto_nhds_unique h (mixed_limit μ hen hu hu lu lu)
    rwa [show μ.prod μ = (mCircle.prod mCircle).restrict (s ×ˢ s) from Measure.prod_restrict s s] at he

end DiskDet.RadialPairMoment
end

/-! Statement in terms of the radial integrals in the manuscript. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace DiskDet.RadialPairMoment
open UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
variable {a r : ℝ}

theorem representative (ha : a^2 < 2) (s : Set B) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ⇑(massL2 (mCircle.restrict s) (restricted_energy ha s) r hr) =ᵐ[Pstd]
    fun x => ∫ z in s, density a r z x ∂mCircle := by
  refine (mem_two (mCircle.restrict s) (restricted_energy ha s) hr).coeFn_toLp.trans ?_
  filter_upwards [approx_eq a r hr.1 hr.2] with x hx
  exact integral_congr_ae (ae_of_all _ hx)

theorem sq_integral (Y : Lp ℝ 2 Pstd) : (∫ x, Y x ^ 2 ∂Pstd) = ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [RCLike.inner_apply, sq]

theorem distance_sq (ha : a^2 < 2) (s : Set B) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (Y : Lp ℝ 2 Pstd) :
    (∫ x, ((∫ z in s, density a r z x ∂mCircle) - Y x) ^ 2 ∂Pstd) =
      dist (massL2 (mCircle.restrict s) (restricted_energy ha s) r hr) Y ^ 2 := by
  rw [dist_eq_norm, ← sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (massL2 (mCircle.restrict s) (restricted_energy ha s) r hr) Y,
    representative ha s hr] with x hx he
  rw [hx, Pi.sub_apply, he]

/-- In the second-moment range, the integral on each fixed set has a
nonnegative limit with explicitly computed first and second moments.
The same random variable works along all deterministic sequences of radii. -/
theorem radial_mean_square (ha : a^2 < 2) (s : Set B) :
    ∃ Y : Lp ℝ 2 Pstd, (∀ᵐ x ∂Pstd, 0 ≤ Y x) ∧
      (∫ x, Y x ∂Pstd) = mCircle.real s ∧
      (∫ x, Y x ^ 2 ∂Pstd) = (∫ p in s ×ˢ s, kernel a 1 p ∂mCircle.prod mCircle) ∧
      ∀ v : ℕ → ℝ, (∀ n, v n ∈ Set.Ico (0 : ℝ) 1) → Tendsto v atTop (𝓝 1) →
        Tendsto (fun n => ∫ x, ((∫ z in s, density a (v n) z x ∂mCircle) - Y x) ^ 2 ∂Pstd)
          atTop (𝓝 0) := by
  obtain ⟨Y,h1,h2,hl⟩ := set_limit ha s
  refine ⟨Y, ?_, h1, (sq_integral Y).trans h2, ?_⟩
  · obtain ⟨u,hu,lu⟩ := radii_exist
    obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp (hl u hu lu)).exists_seq_tendsto_ae
    filter_upwards [hk, ae_all_iff.mpr fun n => representative ha s (hu n)] with x hx he
    apply ge_of_tendsto' hx
    intro n
    rw [he (k n)]
    exact integral_nonneg (fun z => (Real.exp_pos _).le)
  · intro v hv lv
    have hd := (tendsto_iff_dist_tendsto_zero.mp (hl v hv lv)).pow 2
    simp_rw [fun n => distance_sq ha s (hv n) Y]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hd

end DiskDet.RadialPairMoment
end

/-! Deleting a finite block of the harmonic modes preserves vanishing
of radial masses along a sequence, for almost every sample. -/
open MeasureTheory Filter Topology ProbabilityTheory
noncomputable section
namespace DiskDet.RadialPairMoment
open HarmonicMass UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)

private theorem compare_integral (μ : Measure B) {f g : B → ℝ} {C : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hm : Measurable g)
    (h : ∀ z, f z ≤ C * g z) (h' : ∀ z, g z ≤ C * f z) :
    (∫ z, f z ∂μ) ≤ C * (∫ z, g z ∂μ) := by
  by_cases hi : Integrable g μ
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hf) (hi.const_mul C) (ae_of_all _ h)
  · have hn : ¬ Integrable f μ := by
      intro hfi
      apply hi
      apply (hfi.const_mul C).mono' hm.aestronglyMeasurable
      filter_upwards with z
      rw [Real.norm_of_nonneg (hg z)]
      exact h' z
    rw [integral_undef hn, integral_undef hi, mul_zero]

theorem finite_comparison (a : ℝ) (n : ℕ) (x : Ω)
    (hx : Summable (fun j => x j ^ 2 * ‖planeMode j‖ ^ 2)) :
    ∃ C : ℝ, ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ z : B,
      approx a r z (Readout.splice 1 0 n x) ≤ C * approx a r z x ∧
      approx a r z x ≤ C * approx a r z (Readout.splice 1 0 n x) := by
  let f := fun w : ℂ => a / 2 * Readout.partialSum (fun j => mode j w) n x
  have hc : Continuous f := by
    apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    exact continuous_const.smul (continuous_mode j)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Real.exp K, ?_⟩
  intro r hr z
  let w := (r : ℂ) * z.val
  have hw : ‖w‖ < 1 := (radial_norm hr.1 z).trans_lt hr.2
  have ht : Tendsto (fun k => Readout.partialSum (fun j => mode j w) (id k) x)
      atTop (𝓝 (field x w)) :=
    ((field_locally hx).hasSum (mem_ball_zero_iff.mpr hw)).tendsto_sum_nat
  have he := Readout.field_splice id strictMono_id _ x ht 1 0 n
  have he' : Readout.field id (fun j => mode j w) x = field x w := ht.limUnder_eq
  have hb := hK w (mem_closedBall_zero_iff.mpr hw.le)
  rw [Real.norm_eq_abs, abs_le] at hb
  dsimp only [f, w] at hb he he'
  unfold approx weight
  rw [he, he', smul_eq_mul, smul_eq_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

theorem zero_iff_delete (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ) (n : ℕ)
    (v : ℕ → ℝ) (hv : ∀ k, v k ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ x ∂Pstd, Tendsto (fun k => mass μ a (v k) x) atTop (𝓝 0) ↔
      Tendsto (fun k => mass μ a (v k) (Readout.splice 1 0 n x)) atTop (𝓝 0) := by
  filter_upwards [weighted_ae] with x hx
  obtain ⟨C,hC⟩ := finite_comparison a n x hx
  have hm (r : ℝ) (y : Ω) : Measurable (fun z => approx a r z y) := by
    have h := (measurable_approx a r).comp
      (show Measurable (fun z : B => (z,y)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  have hp (r : ℝ) (y : Ω) (z : B) : 0 ≤ approx a r z y := (Real.exp_pos _).le
  have hn (r : ℝ) (y : Ω) : 0 ≤ mass μ a r y := integral_nonneg (hp r y)
  constructor
  · intro h
    have hh := h.const_mul C
    rw [mul_zero] at hh
    refine squeeze_zero (fun k => hn _ _) (fun k => ?_) hh
    exact compare_integral μ (hp _ _) (hp _ _) (hm _ _)
      (fun z => (hC _ (hv k) z).1) (fun z => (hC _ (hv k) z).2)
  · intro h
    have hh := h.const_mul C
    rw [mul_zero] at hh
    refine squeeze_zero (fun k => hn _ _) (fun k => ?_) hh
    exact compare_integral μ (hp _ _) (hp _ _) (hm _ _)
      (fun z => (hC _ (hv k) z).2) (fun z => (hC _ (hv k) z).1)

end DiskDet.RadialPairMoment
end

/-! The radial mass limit of a fixed set of positive normalized arclength
is strictly positive almost surely in the second-moment regime. -/
open MeasureTheory Filter Topology ProbabilityTheory
noncomputable section
namespace DiskDet.RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)

def coordSigma (j : ℕ) := MeasurableSpace.comap (fun x : Ω => x j) inferInstance

theorem delete_measurable (n : ℕ) :
    Measurable[⨆ j ≥ n, coordSigma j] (Readout.splice 1 0 n) := by
  apply (@measurable_pi_iff Ω ℕ (fun _ => ℝ) (⨆ j ≥ n, coordSigma j) _ (Readout.splice 1 0 n)).mpr
  intro j
  by_cases hj : j < n
  · simp only [Readout.splice, hj, if_true, zero_mul]
    exact measurable_const
  · simp only [Readout.splice, hj, if_false, one_mul]
    apply Measurable.of_comap_le
    exact le_iSup_of_le j (le_iSup (fun _ : n ≤ j => coordSigma j) (le_of_not_gt hj))

theorem zero_one (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ)
    (v : ℕ → ℝ) (hv : ∀ k, v k ∈ Set.Ico (0 : ℝ) 1)
    (Y : Ω → ℝ) (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => mass μ a (v k) x) atTop (𝓝 (Y x))) :
    Pstd {x | Y x = 0} = 0 ∨ Pstd {x | Y x = 0} = 1 := by
  have hind : iIndep coordSigma Pstd :=
    iIndepFun_infinitePi (μ := fun _ : ℕ => gaussianReal 0 1)
      (X := fun _ : ℕ => id) (fun _ => measurable_id)
  have hmeas (k : ℕ) : Measurable (mass μ a (v k)) :=
    (measurable_approx a (v k)).stronglyMeasurable.integral_prod_left'.measurable
  apply ChartLimit.zero_one_of_tail_versions Pstd coordSigma
    (fun j => (measurable_pi_apply j).comap_le) hind
  intro n
  let T := {x | Tendsto (fun k => mass μ a (v k) x) atTop (𝓝 0)}
  have ht : MeasurableSet T := measurableSet_tendsto (𝓝 0) hmeas
  refine ⟨Readout.splice 1 0 n ⁻¹' T, ht.preimage (delete_measurable n), ?_⟩
  filter_upwards [hl, zero_iff_delete μ a n v hv] with x hx he
  change (Y x = 0) = (Tendsto (fun k => mass μ a (v k) (Readout.splice 1 0 n x)) atTop (𝓝 0))
  rw [← he]
  exact propext ⟨fun h => h ▸ hx, fun h => tendsto_nhds_unique hx h⟩

theorem limit_positive (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ)
    (v : ℕ → ℝ) (hv : ∀ k, v k ∈ Set.Ico (0 : ℝ) 1)
    (Y : Lp ℝ 2 Pstd) (hmean : 0 < ∫ x, Y x ∂Pstd)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => mass μ a (v k) x) atTop (𝓝 (Y x))) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  rcases zero_one μ a v hv Y hl with h | h
  · have hn : ∀ᵐ x ∂Pstd, Y x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp h
    filter_upwards [hl, hn] with x hx hne
    exact lt_of_le_of_ne (ge_of_tendsto' hx (fun k =>
      integral_nonneg (fun z => (Real.exp_pos _).le))) (Ne.symm hne)
  · have hm : MeasurableSet {x | Y x = 0} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable Y).measurable measurable_const
    have h0 : ∀ᵐ x ∂Pstd, Y x = 0 :=
      (ae_iff_measure_eq hm.nullMeasurableSet).mpr (h.trans measure_univ.symm)
    have he : (∫ x, Y x ∂Pstd) = 0 := by
      rw [integral_congr_ae (show ⇑Y =ᵐ[Pstd] fun _ => 0 from h0)]
      simp
    exact False.elim (hmean.ne' he)

end DiskDet.RadialPairMoment
end

/-! Countable additivity of the set masses as elements of L². -/
open MeasureTheory Filter Topology
noncomputable section
namespace DiskDet.RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
variable {a : ℝ} (ha : a ^ 2 < 2)

def setMass (s : Set B) : Lp ℝ 2 Pstd := (set_limit ha s).choose

theorem setMass_norm (s : Set B) :
    ‖setMass ha s‖ ^ 2 = ∫ p in s ×ˢ s, kernel a 1 p ∂mCircle.prod mCircle :=
  (set_limit ha s).choose_spec.2.1

theorem setMass_empty : setMass ha ∅ = 0 := by
  have h := setMass_norm ha ∅
  simpa using h

theorem setMass_union {s t : Set B} (hd : Disjoint s t) (ht : MeasurableSet t) :
    setMass ha (s ∪ t) = setMass ha s + setMass ha t := by
  obtain ⟨u, hu, lu⟩ := radii_exist
  let A := fun (S : Set B) (i : ℕ) =>
    massL2 (mCircle.restrict S) (restricted_energy ha S) (u i) (hu i)
  have hl (S : Set B) : Tendsto (A S) atTop (𝓝 (setMass ha S)) :=
    (set_limit ha S).choose_spec.2.2 u hu lu
  apply tendsto_nhds_unique (hl (s ∪ t))
  refine ((hl s).add (hl t)).congr' (Eventually.of_forall ?_)
  intro i
  have he (S : Set B) : ⇑(A S i) =ᵐ[Pstd] mass (mCircle.restrict S) a (u i) :=
    (mem_two _ (restricted_energy ha S) (hu i)).coeFn_toLp
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A s i) (A t i), he s, he t, he (s ∪ t),
    (integrable_approx mCircle a (hu i)).prod_left_ae] with x h hs ht' hu' hi
  rw [h, Pi.add_apply, hs, ht', hu']
  exact (setIntegral_union hd ht hi.integrableOn hi.integrableOn).symm

theorem setMass_continuous_below {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsCountablyGenerated (atTop : Filter ι)] {s : ι → Set B}
    (hm : ∀ i, MeasurableSet (s i)) (h : Monotone s) (hU : MeasurableSet (⋃ i, s i)) :
    Tendsto (fun i => setMass ha (s i)) atTop (𝓝 (setMass ha (⋃ i, s i))) := by
  let D := fun i => (⋃ j, s j) \ s i
  have hD (i) : MeasurableSet (D i) := hU.diff (hm i)
  have hd : Antitone D := fun i j hij _ hx => ⟨hx.1, fun hi => hx.2 (h hij hi)⟩
  have h0 : (⋂ i, D i ×ˢ D i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    have h1 (i) : p.1 ∈ D i := (Set.mem_iInter.mp hp i).1
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h1 (Classical.arbitrary ι)).1
    exact (h1 j).2 hj
  have hl := tendsto_setIntegral_of_antitone (fun i => (hD i).prod (hD i))
    (fun _ _ hij => Set.prod_mono (hd hij) (hd hij))
    ⟨Classical.arbitrary ι, (circle_energy ha).integrableOn⟩
  rw [h0, setIntegral_empty] at hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (i) : ‖setMass ha (s i) - setMass ha (⋃ j, s j)‖ = ‖setMass ha (D i)‖ := by
    have hh : setMass ha (⋃ j, s j) = setMass ha (s i) + setMass ha (D i) :=
      (congrArg (setMass ha) (Set.union_diff_cancel (Set.subset_iUnion s i))).symm.trans
        (setMass_union ha Set.disjoint_sdiff_right (hD i))
    rw [hh, sub_add_cancel_left, norm_neg]
  simp_rw [he]
  have hsq : Tendsto (fun i => ‖setMass ha (D i)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [setMass_norm]
    exact hl
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- The sum is unconditional in probability L². This does not yet
choose simultaneous samplewise versions defining a Borel measure. -/
theorem setMass_hasSum {s : ℕ → Set B} (hm : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    HasSum (fun n => setMass ha (s n)) (setMass ha (⋃ n, s n)) := by
  let U := fun F : Finset ℕ => ⋃ i ∈ F, s i
  have hmU (F) : MeasurableSet (U F) := MeasurableSet.biUnion (Finset.countable_toSet F)
    (fun i _ => hm i)
  have hU : Monotone U := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have he : (⋃ F, U F) = ⋃ n, s n := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun F => Set.iUnion_subset fun i => Set.iUnion_subset fun _ => Set.subset_iUnion s i
    · apply Set.iUnion_subset
      intro i
      exact Set.subset_iUnion_of_subset {i} (by simp [U])
  have hadd (F : Finset ℕ) : setMass ha (U F) = ∑ i ∈ F, setMass ha (s i) := by
    induction F using Finset.induction_on with
    | empty => simp [U, setMass_empty]
    | @insert i F hi ih =>
      have hdisj : Disjoint (s i) (U F) := Set.disjoint_iUnion_right.mpr fun j =>
        Set.disjoint_iUnion_right.mpr fun hj => hd (by rintro rfl; contradiction)
      rw [show U (insert i F) = s i ∪ U F by simp [U], setMass_union ha hdisj (hmU F),
        ih, Finset.sum_insert hi]
  have hl := setMass_continuous_below ha hmU hU (he.symm ▸ MeasurableSet.iUnion hm)
  rw [he] at hl
  simp_rw [hadd] at hl
  exact hl

theorem setMass_positive (s : Set B) (hs : 0 < mCircle.real s) :
    ∀ᵐ x ∂Pstd, 0 < setMass ha s x := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  have hl := (set_limit ha s).choose_spec.2.2 u hu lu
  have hmean : (∫ x, setMass ha s x ∂Pstd) = mCircle.real s := (set_limit ha s).choose_spec.1
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  apply limit_positive (mCircle.restrict s) a (u ∘ k) (fun i => hu (k i)) _ (hmean.symm ▸ hs)
  filter_upwards [hk, ae_all_iff.mpr fun n =>
    (mem_two _ (restricted_energy ha s) (hu n)).coeFn_toLp] with x hx he
  exact hx.congr' (Eventually.of_forall fun i => he (k i))

theorem simultaneous_positive {ι : Type*} [Countable ι] (s : ι → Set B)
    (hs : ∀ i, 0 < mCircle.real (s i)) :
    ∀ᵐ x ∂Pstd, ∀ i, 0 < setMass ha (s i) x :=
  ae_all_iff.mpr fun i => setMass_positive ha (s i) (hs i)

end DiskDet.RadialPairMoment
end

open MeasureTheory Filter Topology
noncomputable section
namespace DiskDet.RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary

/-- No positivity, convergence, or chaos law is assumed. The target is
the integral of the actual radial field density with normalized arclength. -/
theorem positive_set_limit {a : ℝ} (ha : a^2 < 2) (s : Set B) (hs : 0 < mCircle.real s) :
    ∃ Y : Lp ℝ 2 Pstd, (∀ᵐ x ∂Pstd, 0 < Y x) ∧
      (∫ x, Y x ∂Pstd) = mCircle.real s ∧
      (∫ x, Y x ^ 2 ∂Pstd) = (∫ p in s ×ˢ s, kernel a 1 p ∂mCircle.prod mCircle) ∧
      ∀ v : ℕ → ℝ, (∀ n, v n ∈ Set.Ico (0 : ℝ) 1) → Tendsto v atTop (𝓝 1) →
        Tendsto (fun n => ∫ x, ((∫ z in s, density a (v n) z x ∂mCircle) - Y x) ^ 2 ∂Pstd)
          atTop (𝓝 0) := by
  let Y := setMass ha s
  have h1 : (∫ x, Y x ∂Pstd) = mCircle.real s := (set_limit ha s).choose_spec.1
  have h2 := setMass_norm ha s
  have hl := (set_limit ha s).choose_spec.2.2
  refine ⟨Y, ?_, h1, (sq_integral Y).trans h2, ?_⟩
  · exact setMass_positive ha s hs
  · intro v hv lv
    have hd := (tendsto_iff_dist_tendsto_zero.mp (hl v hv lv)).pow 2
    simp_rw [fun n => distance_sq ha s (hv n) Y]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hd

end DiskDet.RadialPairMoment
end

end
