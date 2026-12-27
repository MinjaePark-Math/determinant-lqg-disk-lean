import DiskDet.StripGaussianTime

/-! The actual semicircle process in logarithmic time. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable (A : SmoothBasis)

theorem mean_meas (t : ℝ) : Measurable (meanAt A t) :=
  ((Lp.stronglyMeasurable (bulkVector A 0 (exp t))).measurable.comp measurable_fst).add
    ((Lp.stronglyMeasurable (meanVector 0 (exp t))).measurable.comp measurable_snd)

theorem radial_meas (t : ℝ) : Measurable (radial A t) := (mean_meas A t).sub (mean_meas A 0)

theorem mean_memLp (t : ℝ) : MemLp (meanAt A t) 2 freeSource := fullMean_mem A 0 _

theorem radial_memLp (t : ℝ) : MemLp (radial A t) 2 freeSource :=
  (mean_memLp A t).sub (mean_memLp A 0)

theorem mean_cov (s t : ℝ) : covariance (meanAt A s) (meanAt A t) freeSource =
    -2 * max t s + avg 0 (exp s) correction + avg 0 (exp t) correction := by
  rw [meanAt,meanAt,full_mixed_cov A (exp_pos _) (exp_pos _),
    ← exp_strictMono.monotone.map_max,log_exp]

theorem radial_cov (s t : ℝ) : covariance (radial A s) (radial A t) freeSource =
    |s| + |t| - |s-t| := by
  rw [radial,radial,covariance_sub_left (mean_memLp A s) (mean_memLp A 0) ((mean_memLp A t).sub (mean_memLp A 0)),
    covariance_sub_right (mean_memLp A s) (mean_memLp A t) (mean_memLp A 0),
    covariance_sub_right (mean_memLp A 0) (mean_memLp A t) (mean_memLp A 0),
    mean_cov,mean_cov,mean_cov,mean_cov,max_self]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem separated_cov {s t u v : ℝ} (h : s ≤ t) (h' : t ≤ u) (h'' : u ≤ v) :
    covariance (radial A t - radial A s) (radial A v - radial A u) freeSource = 0 := by
  rw [covariance_sub_left (radial_memLp A t) (radial_memLp A s)
      ((radial_memLp A v).sub (radial_memLp A u)),
    covariance_sub_right (radial_memLp A t) (radial_memLp A v) (radial_memLp A u),
    covariance_sub_right (radial_memLp A s) (radial_memLp A v) (radial_memLp A u),
    radial_cov,radial_cov,radial_cov,radial_cov,
    abs_of_nonpos (sub_nonpos.mpr (h'.trans h'')),abs_of_nonpos (sub_nonpos.mpr h'),
    abs_of_nonpos (sub_nonpos.mpr (h.trans (h'.trans h''))),
    abs_of_nonpos (sub_nonpos.mpr (h.trans h'))]
  ring

theorem increment_variance (t s : ℝ) :
    variance (radial A t - radial A s) freeSource = 2 * |t-s| := by
  rw [← covariance_self (X := radial A t - radial A s) (μ := freeSource) ((radial_meas A t).sub (radial_meas A s)).aemeasurable,
    covariance_sub_left (radial_memLp A t) (radial_memLp A s)
      ((radial_memLp A t).sub (radial_memLp A s)),
    covariance_sub_right (radial_memLp A t) (radial_memLp A t) (radial_memLp A s),
    covariance_sub_right (radial_memLp A s) (radial_memLp A t) (radial_memLp A s),
    radial_cov,radial_cov,radial_cov,radial_cov,sub_self,sub_self,abs_zero,abs_sub_comm s t]
  ring

theorem increment_law (t s : ℝ) :
    MeasurePreserving (radial A t - radial A s) freeSource
      (gaussianReal 0 (2 * |t-s|.toNNReal)) := by
  refine ⟨(radial_meas A t).sub (radial_meas A s),?_⟩
  rw [((radial_linear A t).sub (radial_linear A s)).gaussian,increment_variance,
    Real.toNNReal_mul (by norm_num)]
  norm_num

theorem radial_law (t : ℝ) :
    MeasurePreserving (radial A t) freeSource (gaussianReal 0 (2 * |t|.toNNReal)) := by
  simpa only [show radial A 0 = 0 from sub_self _,sub_zero] using increment_law A t 0

end DiskDet.DiameterGreen
