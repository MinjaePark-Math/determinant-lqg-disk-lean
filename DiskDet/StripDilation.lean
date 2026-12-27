import DiskDet.StripScale
import DiskDet.StripIndependence

/-! Dilation of semicircle averages centered by their radial component. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {b r s : ℝ} (A : SmoothBasis)

open WithLp

theorem linear_law {ι : Type*} [Fintype ι] {X Y : ι → FreeSample → ℝ}
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i))
    (hx' : ∀ i, MemLp (X i) 2 freeSource) (hy' : ∀ i, MemLp (Y i) 2 freeSource)
    (hl : ∀ i, LinearNoise (X i)) (hl' : ∀ i, LinearNoise (Y i))
    (h : ∀ i j, covariance (X i) (X j) freeSource = covariance (Y i) (Y j) freeSource) :
    freeSource.map (fun x i => X i x) = freeSource.map (fun x i => Y i x) := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he : freeSource.map (fun x => e (fun i => X i x)) =
      freeSource.map (fun x => e (fun i => Y i x)) := by
    apply Measure.ext_of_charFun
    funext t
    simp only [e,MeasurableEquiv.coe_toLp]
    rw [char_combo hx,char_combo hy,
      linear_char (LinearNoise.sum _ _ (fun i => (hl i).smul (t i))),
      linear_char (LinearNoise.sum _ _ (fun i => (hl' i).smul (t i))),
      variance_sum (fun i => (hx' i).const_smul (t i)),
      variance_sum (fun i => (hy' i).const_smul (t i))]
    simp_rw [covariance_smul_left,covariance_smul_right,h]
  have h₁ := congrArg (fun μ => Measure.map e.symm μ) he
  dsimp only at h₁
  rw [Measure.map_map e.symm.measurable (show Measurable (fun x => e (fun i => X i x)) from e.measurable.comp (measurable_pi_lambda _ hx)),
    Measure.map_map e.symm.measurable (show Measurable (fun x => e (fun i => Y i x)) from e.measurable.comp (measurable_pi_lambda _ hy))] at h₁
  exact h₁

theorem full_linear (x : ℝ) (hr : 0 < r) : LinearNoise (fullMean A x r) :=
  ⟨bulkVector A x r,meanVector x r,series_first _,
    gaussianSpace_first (mean_mem x hr),EventuallyEq.rfl⟩

theorem full_meas (x r : ℝ) : Measurable (fullMean A x r) :=
  ((Lp.stronglyMeasurable (bulkVector A x r)).measurable.comp measurable_fst).add
    ((Lp.stronglyMeasurable (meanVector x r)).measurable.comp measurable_snd)

theorem diff_meas (x r : ℝ) : Measurable (difference A x r) :=
  (full_meas A _ _).sub (full_meas A _ _)

theorem diff_mem (x r : ℝ) : MemLp (difference A x r) 2 freeSource :=
  (fullMean_mem A _ _).sub (fullMean_mem A _ _)

theorem diff_linear {x : ℝ} (hx : x ≠ 0) (hr : 0 < r) : LinearNoise (difference A x r) :=
  (full_linear A _ hr).sub (full_linear A _ (abs_pos.mpr hx))

theorem joint_dilation {ι : Type*} [Fintype ι] (hb : 0 < b) (x r : ι → ℝ)
    (hx : ∀ i, x i ≠ 0) (hr : ∀ i, 0 < r i) :
    freeSource.map (fun ω i => difference A (b*x i) (b*r i) ω) =
      freeSource.map (fun ω i => difference A (x i) (r i) ω) :=
  linear_law (X := fun i => difference A (b*x i) (b*r i))
    (Y := fun i => difference A (x i) (r i))
    (fun _ => diff_meas A _ _) (fun _ => diff_meas A _ _)
    (fun _ => diff_mem A _ _) (fun _ => diff_mem A _ _)
    (fun i => diff_linear A (mul_ne_zero hb.ne' (hx i)) (mul_pos hb (hr i)))
    (fun i => diff_linear A (hx i) (hr i))
    (fun i j => difference_cov A hb (hx i) (hx j) (hr i) (hr j))

end DiskDet.DiameterGreen
