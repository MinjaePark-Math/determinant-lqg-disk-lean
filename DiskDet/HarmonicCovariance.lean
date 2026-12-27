import DiskDet.HarmonicLocal
import DiskDet.HarmonicKernel
import DiskDet.FullFieldGaussian

/-! # Covariance of the Gaussian harmonic series on the disk

We compute pointwise laws of the actual locally uniform random series
under the standard product measure. Pairing its probability L² limits
gives the logarithmic kernel, including the diagonal. The same kernel
gives the variance of every finite real linear combination.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal
set_option maxHeartbeats 500000
noncomputable section
namespace DiskDet.HarmonicMass

local notation "Pstd" => Loops.coordinateLaw 1
open HarmonicKernel

private theorem paired (z w : ℂ) (k : ℕ) :
    mode (2 * k) z * mode (2 * k) w + mode (2 * k + 1) z * mode (2 * k + 1) w =
      (2 / ((k + 1 : ℕ) : ℝ)) *
      ((z^(k + 1)).re * (w^(k + 1)).re + (z^(k + 1)).im * (w^(k + 1)).im) := by
  simp only [mode, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
    show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, if_true,
    one_ne_zero, if_false]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  rw [mul_mul_mul_comm (Real.sqrt _), ← sq, Real.sq_sqrt (by positivity), mul_add]

private theorem paired_series {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => mode (2 * k) z * mode (2 * k) w +
      mode (2 * k + 1) z * mode (2 * k + 1) w) (K z w) := by
  simp_rw [paired]
  simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, zero_mul,
    sub_zero] using (hasSum_nat_add_iff' 1).mpr (covariance_series hz hw)

private theorem point_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j => mode j z ^ 2) := by
  have h := (paired_series hz hz).summable
  apply Summable.even_add_odd
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      rw [sq]
      exact le_add_of_nonneg_right (mul_self_nonneg _)) h
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      rw [sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)) h

/-- Covariance sum with the two parities indexed separately. -/
theorem mode_covariance {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun j => mode j z * mode j w) (K z w) := by
  have hs : Summable (fun j => mode j z * mode j w) := by
    apply Summable.of_norm_bounded ((point_summable hz).add (point_summable hw))
    intro j
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (mode j z + mode j w),
      sq_nonneg (mode j z - mode j w), sq_nonneg (mode j z), sq_nonneg (mode j w)]
  have he := hs.comp_injective (i := fun k => 2 * k) (by intro i j h; dsimp at h; omega)
  have ho := hs.comp_injective (i := fun k => 2 * k + 1) (by intro i j h; dsimp at h; omega)
  have hp := he.hasSum.add ho.hasSum
  rw [← hp.unique (paired_series hz hw)]
  exact HasSum.even_add_odd he.hasSum ho.hasSum

private theorem point_norm_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j => ‖mode j z‖ ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using point_summable hz

/-- Point evaluation as a random variable in probability L². -/
def pointL2 (z : ℂ) : Lp ℝ 2 Pstd :=
  ∑' j, Series.mode (GaussianSeries.coord j) (mode j z)

theorem field_ae_pointL2 {z : ℂ} (hz : ‖z‖ < 1) :
    (fun x => field x z) =ᵐ[Pstd] pointL2 z := by
  obtain ⟨s, hs, h⟩ := GaussianSeries.exists_subsequence_partial_ae
    (fun j => mode j z) (point_norm_summable hz)
  filter_upwards [weighted_ae, h] with x hx ht
  have hp := ((field_locally hx).hasSum (mem_ball_zero_iff.mpr hz)).tendsto_sum_nat
  exact tendsto_nhds_unique (hp.comp hs.tendsto_atTop) ht

theorem point_memLp {z : ℂ} (hz : ‖z‖ < 1) : MemLp (fun x => field x z) 2 Pstd :=
  (Lp.memLp (pointL2 z)).ae_eq (field_ae_pointL2 hz).symm

theorem pointL2_inner {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ⟪pointL2 z, pointL2 w⟫_ℝ = K z w := by
  have ht {u : ℂ} (hu : ‖u‖ < 1) :=
    (GaussianSeries.gaussian_mode_summable (fun j => mode j u)
      (point_norm_summable hu)).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique ((ht hz).inner (𝕜 := ℝ) (ht hw))
  refine (mode_covariance hz hw).tendsto_sum_nat.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
  · simp [Series.mode_inner, orthonormal_iff_ite.mp GaussianSeries.coord_orthonormal,
      RCLike.inner_apply, mul_comm]
  · intro j _ hji
    rw [Series.mode_inner, GaussianSeries.coord_orthonormal.2 hji.symm, zero_mul]

theorem field_product {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (∫ x, field x z * field x w ∂Pstd) = K z w := by
  rw [← pointL2_inner hz hw, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_ae_pointL2 hz, field_ae_pointL2 hw] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

private theorem gaussian_of_series {v : ℕ → ℝ} {Y : (ℕ → ℝ) → ℝ} {a : ℝ}
    (hv : HasSum (fun j => v j ^ 2) a)
    (hY : ∀ᵐ x ∂Pstd, HasSum (fun j => x j * v j) (Y x)) :
    (Pstd).map Y = gaussianReal 0 a.toNNReal := by
  have hs : Summable (fun j => ‖v j‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.summable
  have he : Y =ᵐ[Pstd] Readout.field id v := by
    filter_upwards [hY] with x hx
    exact hx.tendsto_sum_nat.limUnder_eq.symm
  rw [Measure.map_congr he]
  have h := FullField.projected_standard v hs (ContinuousLinearMap.id ℝ ℝ)
  change ((Pstd).map (Readout.field id v)).map id =
    gaussianReal 0 ⟨∑' j, v j ^ 2, _⟩ at h
  rw [Measure.map_id] at h
  rw [h]
  congr 1
  apply NNReal.eq
  have ha : 0 ≤ a := hv.tsum_eq ▸ tsum_nonneg (fun j => sq_nonneg (v j))
  exact hv.tsum_eq.trans (Real.coe_toNNReal _ ha).symm

theorem field_gaussian {z : ℂ} (hz : ‖z‖ < 1) :
    (Pstd).map (fun x => field x z) = gaussianReal 0 (K z z).toNNReal := by
  refine gaussian_of_series (v := fun j => mode j z) ?_ ?_
  · simpa only [sq] using mode_covariance hz hz
  · filter_upwards [weighted_ae] with x hx
    exact (field_locally hx).hasSum (mem_ball_zero_iff.mpr hz)

theorem field_mean {z : ℂ} (hz : ‖z‖ < 1) : (∫ x, field x z ∂Pstd) = 0 := by
  have hi : IdentDistrib (fun x => field x z) id Pstd (gaussianReal 0 (K z z).toNNReal) :=
    ⟨(point_memLp hz).aemeasurable, measurable_id.aemeasurable,
      by rw [field_gaussian hz, Measure.map_id]⟩
  exact hi.integral_eq.trans integral_id_gaussianReal

/-- Covariance of the locally uniform harmonic Gaussian series, on the
whole open disk including the diagonal and the center. -/
theorem field_covariance {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    covariance (fun x => field x z) (fun x => field x w) Pstd = K z w := by
  letI : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
  rw [covariance_eq_sub (point_memLp hz) (point_memLp hw), field_mean hz, zero_mul, sub_zero]
  exact field_product hz hw

variable {ι : Type*}

/-- Quadratic form for the variance of a finite linear combination. -/
theorem linear_variance (s : Finset ι) (c : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    HasSum (fun j => (∑ i ∈ s, c i * mode j (z i)) ^ 2)
      (∑ i ∈ s, ∑ k ∈ s, c i * c k * K (z i) (z k)) := by
  have hs : HasSum
      (fun j => ∑ i ∈ s, ∑ k ∈ s, c i * c k * (mode j (z i) * mode j (z k)))
      (∑ i ∈ s, ∑ k ∈ s, c i * c k * K (z i) (z k)) :=
    hasSum_sum fun i hi => hasSum_sum fun k hk =>
      (mode_covariance (hz i hi) (hz k hk)).mul_left _
  refine hs.congr_fun fun j => ?_
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Every finite linear combination of interior point values is centered
Gaussian, with the covariance quadratic form as its variance. -/
theorem field_linear_gaussian (s : Finset ι) (c : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    (Pstd).map (fun x => ∑ i ∈ s, c i * field x (z i)) =
      gaussianReal 0 (∑ i ∈ s, ∑ k ∈ s, c i * c k * K (z i) (z k)).toNNReal := by
  apply gaussian_of_series (linear_variance s c z hz)
  filter_upwards [weighted_ae] with x hx
  have hs : HasSum (fun j => ∑ i ∈ s, c i * (x j * mode j (z i)))
      (∑ i ∈ s, c i * field x (z i)) :=
    hasSum_sum fun i hi =>
      ((field_locally hx).hasSum (mem_ball_zero_iff.mpr (hz i hi))).mul_left _
  refine hs.congr_fun fun j => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem field_zero (x : ℕ → ℝ) : field x 0 = 0 := by
  simp [field, term]

end DiskDet.HarmonicMass
