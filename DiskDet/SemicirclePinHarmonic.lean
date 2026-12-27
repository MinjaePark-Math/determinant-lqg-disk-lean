import DiskDet.SemicirclePinKernel

/-! # The harmonic contribution to the arc potential
The deterministic series for the pinning correction represents the
angular integral of the harmonic logarithmic kernel in the disk.
The same potential gives the harmonic contribution to the pin variance. -/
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

open HarmonicKernel
variable (x : ℝ) {r : ℝ}

def pinK (x r : ℝ) (z : ℂ) := avg x r (fun w => K z (chart w))

theorem pinK_inner (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    pinK x r z = ⟪pointL2 z,meanVector x r⟫_ℝ := by
  rw [← test_avg _ x hr]
  apply arc_congr_open
  intro θ hθ
  exact (pointL2_inner hz (chart_lt (arch_pos x hr hθ))).symm

theorem pinK_series (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => avg x r (mode j ∘ chart) * mode j z) (pinK x r z) := by
  have hs : Summable (fun i => ‖mode i z‖ ^ 2) := by
    simpa only [Real.norm_eq_abs,sq_abs,← sq] using (mode_covariance hz hz).summable
  rw [pinK_inner x hr hz,real_inner_comm]
  have hm := (GaussianSeries.gaussian_mode_summable _ hs).hasSum.mapL (innerSL ℝ (meanVector x r))
  convert hm using 1
  funext j
  change _ = ⟪meanVector x r,Series.mode (GaussianSeries.coord j) (mode j z)⟫_ℝ
  rw [scalar_mode,real_inner_smul_right,real_inner_comm,coord_mean x hr,mul_comm]

theorem pinK_plane_sum (hr : 0 < r) :
    Summable (fun j => avg x r (mode j ∘ chart) • planeMode j) := by
  have hs : Summable (fun j => ‖avg x r (mode j ∘ chart)‖^2) := by
    simp_rw [← coord_mean x hr]
    exact GaussianSeries.coord_orthonormal.inner_products_summable _
  apply Summable.of_norm_bounded (hs.add plane_summable)
  intro j
  rw [norm_smul]
  nlinarith [sq_nonneg (‖avg x r (mode j ∘ chart)‖ - ‖planeMode j‖),
    sq_nonneg ‖avg x r (mode j ∘ chart)‖,sq_nonneg ‖planeMode j‖]

theorem pinK_represents (hr : 0 < r) :
    Represents (pinHarmonic x r) (pinK x r) := by
  have hs := (pinK_plane_sum x hr).hasSum
  have hp := identify_series _ (pinK x r) hs
    (fun z hz => (pinK_series x hr (mem_ball_zero_iff.mp hz)).tendsto_sum_nat)
  have ht := hs.mapL observe
  simp only [map_smul] at ht
  rw [(pinHarmonic_sum x hr).unique ht]
  exact represents_observe hp

theorem pinK_energy (hr : 0 < r) :
    avg x r (pinK x r ∘ chart) = ‖meanVector x r‖^2 :=
  (harmonic_mean_square x hr).symm


end DiskDet.Semicircle
end
