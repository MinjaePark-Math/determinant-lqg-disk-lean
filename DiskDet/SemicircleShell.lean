import DiskDet.SemicircleBarrier

/-! # Mixed covariance estimates on logarithmic distance shells -/
open MeasureTheory Real Filter Topology Set
open scoped ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Chart UniformEmbedding
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => FreeSample
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

open HarmonicKernel Barrier
open scoped ComplexConjugate InnerProductSpace
variable {x y r C : ℝ} {z : ℂ} {k : ℕ}

theorem chart_lip_real (hz : 0 ≤ z.im) (y : ℝ) :
    ‖chart z - chart y‖ ≤ 2 * ‖z - y‖ := by
  rw [chart_sub hz (by simp),norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one]
  have h := one_le_mul_of_one_le_of_one_le (den_lb hz) (den_lb (z := y) (by simp))
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_le_self (by positivity) h

theorem cross_lower (hz : 0 ≤ z.im) (hd : ‖z - y‖ ≤ 2 * delta k) :
    2 * scale k - 2 * log 5 ≤ cross z y (R k) := by
  have he : chart y * conj (chart y) = 1 := by
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,chart_real]
  have hh : ‖1-chart z * conj ((R k:ℂ) * chart y)‖ =
      ‖chart y - (R k:ℂ) * chart z‖ := by
    rw [map_mul,Complex.conj_ofReal,
      show 1 - chart z * ((R k:ℂ) * conj (chart y)) =
        (chart y - (R k:ℂ) * chart z) * conj (chart y) by rw [sub_mul,he]; ring,
      norm_mul,Complex.norm_conj,chart_real,mul_one]
  have hp : 0 < ‖chart y - (R k:ℂ) * chart z‖ := by
    rw [← hh]
    exact norm_pos_iff.mpr (cross_ne hz y (Rpos k).le (Rlt k))
  have hn : ‖chart z - (R k:ℂ) * chart z‖ ≤ delta k := by
    rw [← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (Rlt k))]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (Rlt k).le) (chart_le hz)).trans
      (by nlinarith [Rspec k,Rlt k,Rpos k])
  have hu : ‖chart y - (R k:ℂ) * chart z‖ ≤ 5 * delta k := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (chart z) _).trans ?_
    rw [norm_sub_rev (chart y)]
    linarith only [chart_lip_real hz y,hd,hn]
  have h := log_le_log hp hu
  rw [log_mul (by norm_num) (delta_pos k).ne',delta,log_exp] at h
  rw [cross,K,hh]
  linarith only [h]

theorem mixed_lower (hr : 0 < r) (hk : r ≤ delta k) (hd : |x-y| ≤ delta k) :
    2 * scale k - 2 * log 5 ≤ mixed x r y (R k) := by
  unfold mixed
  rw [← avg_const x r (2 * scale k - 2 * log 5)]
  apply avg_compare (good_const _ _ _) (good_cross x y hr (Rpos k).le (Rlt k))
  intro θ hθ
  apply cross_lower (arch_pos x hr hθ).le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (x:ℂ) _).trans ?_
  rw [radius x θ hr,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem pair_shell_upper (hr : 0 < r) (hk : r ≤ delta k)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hd : delta (k+1) ≤ max r |x-y|) :
    fullPair hr hr (x,y) ≤ 2 * scale k + (6 + 4*C + traceConst^2) := by
  have he := (log_le_log (delta_pos _) hd).trans (avg_trunc_lower x y hr hr)
  rw [delta,log_exp,show scale (k+1) = scale k + 1 by simp [scale]] at he
  have hp := harmonic_upper x y hr hr
  rw [paired_eq correction_cont x r y hr] at hp
  have h := (le_abs_self _).trans (dirPair_bound hr hr (x,y))
  rw [fullPair]
  linarith only [h,he,hp,correction_bound hx,correction_bound hy,
    le_of_abs_le (correction_error x hr),le_of_abs_le (correction_error y hr),hk,delta_lt k]

end DiskDet.Semicircle
end
