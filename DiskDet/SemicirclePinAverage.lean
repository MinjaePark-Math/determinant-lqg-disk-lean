import DiskDet.SemicirclePinBoundary
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! # The boundary mean of the explicit logarithmic offset
Integrate the harmonic contribution first on interior circles and pass
to the boundary by continuity on the closed disk. -/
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

open Metric Real InnerProductSpace

theorem pinK_interior_mean {ρ : ℝ} (hρ : |ρ| < 1) :
    circleAverage (pinK 0 1) 0 ρ = 0 := by
  let a := fun j => avg 0 1 (mode j ∘ chart)
  have hs : Summable (fun j => a j ^ 2) := by
    have h := GaussianSeries.coord_orthonormal.inner_products_summable (meanVector 0 1)
    simpa only [coord_mean 0 one_pos,Real.norm_eq_abs,sq_abs] using h
  have hw : Summable (fun j => a j ^ 2 * ‖planeMode j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      (hs.mul_right (∑' j, ‖planeMode j‖ ^ 2))
    intro j
    exact mul_le_mul_of_nonneg_left (plane_summable.le_tsum j (fun _ _ => sq_nonneg _))
      (sq_nonneg _)
  have he : EqOn (pinK 0 1) (field a) (sphere 0 |ρ|) := by
    intro z hz
    have hl : ‖z‖ < 1 := (mem_sphere_zero_iff_norm.mp hz).trans_lt hρ
    exact (pinK_series 0 one_pos hl).unique ((field_locally hw).hasSum (mem_ball_zero_iff.mpr hl))
  have hh : HarmonicOnNhd (field a) (closedBall 0 |ρ|) :=
    fun _ hz => field_harmonic hw _ (closedBall_subset_ball hρ hz)
  rw [circleAverage_congr_sphere he,HarmonicOnNhd.circleAverage_eq hh,field_zero]

theorem radial_average_limit {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    Tendsto (fun r => circleAverage f 0 r) (𝓝[<] (1:ℝ)) (𝓝 (circleAverage f 0 1)) := by
  have ha : ∀ᶠ r in 𝓝[<] (1:ℝ), |r| < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with r hr hr'
    exact abs_lt.mpr ⟨hr',hr⟩
  have hm (θ : ℝ) {r : ℝ} (hr : |r| ≤ 1) : circleMap 0 r θ ∈ closedBall (0:ℂ) 1 := by
    apply mem_closedBall_zero_iff.mpr
    simpa [circleMap,norm_mul] using hr
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf
  unfold circleAverage
  simp only [smul_eq_mul,intervalIntegral.integral_of_le two_pi_pos.le]
  apply tendsto_const_nhds.mul
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[<] (1:ℝ))
    (F := fun r θ => f (circleMap 0 r θ)) (f := fun θ => f (circleMap 0 1 θ))
    (fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [ha] with r hr
    exact (hf.comp_continuous (continuous_circleMap 0 r) (fun θ => hm θ hr.le)).aestronglyMeasurable
  · filter_upwards [ha] with r hr
    exact ae_of_all _ fun θ => hC _ (hm θ hr.le)
  refine ae_of_all _ fun θ => ?_
  have ht : Continuous (fun r : ℝ => circleMap 0 r θ) := by unfold circleMap; fun_prop
  exact (hf _ (hm θ (show |(1:ℝ)| ≤ 1 by norm_num))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.continuousAt.continuousWithinAt,
      ha.mono fun _ h => hm θ h.le⟩)

theorem pinK_boundary_mean : circleAverage (pinK 0 1) 0 1 = 0 := by
  refine tendsto_nhds_unique (radial_average_limit (pinK_closed 0 one_pos)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with r hr hr'
  exact (pinK_interior_mean (abs_lt.mpr ⟨hr',hr⟩)).symm

theorem offset_boundary_mean : circleAverage CayleyKernel.offset 0 1 = -pinEnergy/2 := by
  have he : circleAverage (pinK 0 1) 0 1 =
      circleAverage (CayleyKernel.offset + (fun _ => avg 0 1 correction)) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    exact pinK_boundary (by simpa using mem_sphere_zero_iff_norm.mp hz)
  rw [pinK_boundary_mean,circleAverage_add offset_continuous.continuousOn.circleIntegrable'
    (circleIntegrable_const _ _ _),circleAverage_const] at he
  rw [pinEnergy_eq]
  linarith only [he]


end DiskDet.Semicircle
end
