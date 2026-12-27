import DiskDet.SemicirclePinLaw
import DiskDet.SemicircleProjection

/-! # Deterministic tests of the pinning correction
The two terms of the covariance vector are evaluated by the same
semicircle averages as the input field. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass Sobolev
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

open GaussianSeries
variable (B : SmoothBasis) (x : ℝ) {r : ℝ}

theorem coord_series_inner (c : ℕ → ℝ) (hc : Summable (fun j => ‖c j‖^2)) (i : ℕ) :
    ⟪coord i,∑' j, Series.mode (coord j) (c j)⟫_ℝ = c i := by
  have h := (gaussian_mode_summable c hc).hasSum.mapL (innerSL ℝ (coord i))
  change HasSum (fun j => ⟪coord i,Series.mode (coord j) (c j)⟫_ℝ) _ at h
  refine h.tsum_eq.symm.trans ?_
  rw [tsum_eq_single i]
  · rw [scalar_mode,real_inner_smul_right,real_inner_self_eq_norm_sq,
      coord_orthonormal.1 i]
    simp
  intro j hj
  rw [scalar_mode,real_inner_smul_right,coord_orthonormal.2 hj.symm,mul_zero]

theorem covector_weak_series (v : ℕ → H0) (hv : Summable (fun j => ‖v j‖^2))
    (Z : H) (L : H0 →L[ℝ] ℝ) :
    HasSum (fun j => ⟪coord j,Z⟫_ℝ * L (v j)) (L (covector v Z)) := by
  rw [covector_proj,real_inner_comm]
  have h := ((gaussian_mode_summable v hv).hasSum.mapL (L.compLpL 2 Pstd)).mapL (innerSL ℝ Z)
  have he (j) : L.compLpL 2 Pstd (Series.mode (coord j) (v j)) = L (v j) • coord j := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (Series.mode (coord j) (v j)),
      (ContinuousLinearMap.toSpanSingleton ℝ (v j)).coeFn_compLp (coord j),
      Lp.coeFn_smul (L (v j)) (coord j)] with z h k h'
    rw [h,h',Series.mode,k]
    simp [mul_comm]
  convert h using 1
  funext j
  change _ = ⟪Z,L.compLpL 2 Pstd (Series.mode (coord j) (v j))⟫_ℝ
  rw [he,real_inner_smul_right,real_inner_comm,mul_comm]

theorem bulk_covector_eq (hr : 0 < r) :
    covector (bulk B.e) (bulkVector B x r) = Chart.embedding (traceVector x hr) := by
  let b := HilbertBasis.mk B.ortho B.total.ge
  have he (i : ℕ) : Chart.embedding (b i) = bulk B.e i := by
    simp only [b,HilbertBasis.coe_mk,Function.comp_apply,Chart.embedding,
      ContinuousLinearMap.comp_apply,toL2_into,bulk]
  apply ext_inner_left ℝ
  intro t
  have hv := covector_weak_series _ (bulk_summable B.e B.ortho) (bulkVector B x r)
    (innerSL ℝ t)
  refine hv.unique ?_
  have h := (((b.hasSum_repr (traceVector x hr)).mapL Chart.embedding).mapL (innerSL ℝ t))
  convert h using 1
  funext i
  change _ = ⟪t,Chart.embedding ((b.repr (traceVector x hr) i) • b i)⟫_ℝ
  rw [map_smul,he,real_inner_smul_right,HilbertBasis.repr_apply_apply,real_inner_comm _ (b i),
    trace_inner]
  have hi : ⟪coord i,bulkVector B x r⟫_ℝ = traceValue x r (B.e i) :=
    coord_series_inner _ (coeff_summable x hr B) i
  rw [hi]
  simp only [b,HilbertBasis.coe_mk,Function.comp_apply,trace_apply]
  rfl

theorem coord_point (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ⟪coord j,pointL2 z⟫_ℝ = mode j z := by
  have hs : Summable (fun i => ‖mode i z‖ ^ 2) := by
    simpa only [Real.norm_eq_abs,sq_abs,← sq] using (mode_covariance hz hz).summable
  exact coord_series_inner _ hs j

theorem coord_mean (hr : 0 < r) (j : ℕ) :
    ⟪coord j,meanVector x r⟫_ℝ = avg x r (mode j ∘ chart) := by
  rw [← test_avg _ x hr,avg,avg,intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  exact coord_point j (chart_lt (arch_pos x hr hθ))

theorem harmonic_covector_series (hr : 0 < r) (L : H0 →L[ℝ] ℝ) :
    HasSum (fun j => avg x r (mode j ∘ chart) * L (harmonicImage j))
      (L (covector harmonicImage (meanVector x r))) := by
  simp_rw [← coord_mean x hr]
  exact covector_weak_series _ harmonic_summable _ _


end DiskDet.Semicircle
end
