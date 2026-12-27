import DiskDet.FourierWeights

/-! # Two-point estimate for the finite radial approximations

The two radii need not agree. The logarithmic kernel in the exponent
is exactly the cross covariance, with no diagonal normalization left.
-/
open MeasureTheory Complex Set Metric Filter InnerProductSpace
open scoped ComplexConjugate ContDiff RealInnerProductSpace Topology
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
noncomputable section
namespace DiskDet.Sobolev
open HarmonicKernel

namespace Chart
open HarmonicMass HalfPlane
local notation "Pstd" => Loops.coordinateLaw 1
attribute [local instance] prob_std

variable (c : Chart) {ι : Type} [Fintype ι]

open UniformEmbedding ProbabilityTheory
open scoped ENNReal

theorem pair_gaussian (v w : D) :
    let V := K v v + K w w + 2 * K v w
    0 ≤ V ∧ (Pstd).map (fun x => field (clean x) v + field (clean x) w) =
      gaussianReal 0 V.toNNReal := by
  let z := fun i : Bool => if i then v.val else w.val
  have hz (i) (_ : i ∈ Finset.univ) : ‖z i‖ < 1 := by
    cases i
    · exact mem_ball_zero_iff.mp w.property
    · exact mem_ball_zero_iff.mp v.property
  have he : K w v = K v w := by
    rw [← Neumann.kernel_pairing,← Neumann.kernel_pairing,real_inner_comm]
  have hk : (∑ i : Bool, ∑ j : Bool, (1 : ℝ) * 1 * K (z i) (z j)) =
      K v v + K w w + 2 * K v w := by
    simp [z,he]
    ring
  have h := linear_variance _ (fun _ => 1) z hz
  rw [hk] at h
  refine ⟨hasSum_le (fun _ => sq_nonneg _) hasSum_zero h,?_⟩
  have hl := field_linear_gaussian _ (fun _ => 1) z hz
  rw [hk] at hl
  refine Eq.trans (Measure.map_congr ?_) hl
  filter_upwards [clean_ae] with x hx
  simp [hx,z]

theorem cross_density (a : ℝ) {r t : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ht : 0 < t) (ht' : t < 1) (z y : Boundary) :
    (∫⁻ x, ENNReal.ofReal (density a r x z * density a t x y) ∂Pstd) =
      ENNReal.ofReal (Real.exp (a^2 / 4 * K (radialPoint r z) (radialPoint t y))) := by
  let v := radialPoint r z
  let w := radialPoint t y
  let V := K v v + K w w + 2 * K v w
  let d := Real.exp (a^2 / 4 * K v w)
  let H := fun x => field (clean x) v + field (clean x) w
  obtain ⟨hv,hl⟩ := pair_gaussian v w
  have hm : (Pstd).map H = gaussianReal 0 (2 * (V/2)).toNNReal := by
    rw [show 2 * (V/2) = V by ring]
    exact hl
  have he (x : ℕ → ℝ) :
      density a r x z * density a t x y = d * weight a (V/2) (H x) := by
    have h1 : K v v = 2 * timeAt r := radial_variance hr hr' (time_spec hr hr').2 z
    have h2 : K w w = 2 * timeAt t := radial_variance ht ht' (time_spec ht ht').2 y
    change weight a (timeAt r) (field (clean x) v) *
      weight a (timeAt t) (field (clean x) w) = _
    unfold weight d H V
    rw [← Real.exp_add,← Real.exp_add,h1,h2]
    congr 1
    ring
  have hD : 0 ≤ d := (Real.exp_pos _).le
  simp_rw [he, ENNReal.ofReal_mul hD]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mean_weight (div_nonneg hv (by norm_num)) hm a,mul_one]

end Chart
end DiskDet.Sobolev

