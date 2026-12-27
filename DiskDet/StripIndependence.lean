import DiskDet.StripIncrements
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Independence for disjoint increments, via the joint characteristic function. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev Semicircle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
open WithLp
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {X : ι → FreeSample → ℝ}

theorem char_combo (hm : ∀ i, Measurable (X i)) (t : EuclideanSpace ℝ ι) :
    charFun (freeSource.map (fun x => toLp 2 (fun i => X i x))) t =
    charFun (freeSource.map (∑ i, t i • X i)) 1 := by
  have hf : Measurable (fun x => (toLp 2 (fun i => X i x) : EuclideanSpace ℝ ι)) := by
    fun_prop
  have hg : Measurable (∑ i, t i • X i) := by
    have he : (∑ i, t i • X i) = fun x => ∑ i, t i • X i x := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply]
    rw [he]
    exact Finset.measurable_sum _ fun i _ => (measurable_const (a := t i)).smul (hm i)
  rw [charFun_apply,charFun_apply,integral_map hf.aemeasurable (by fun_prop),
    integral_map hg.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [PiLp.inner_apply,RCLike.inner_apply,Finset.sum_apply]

theorem orthogonal_variance (hh : ∀ i, MemLp (X i) 2 freeSource)
    (ho : Pairwise (fun i j => covariance (X i) (X j) freeSource = 0)) (t : EuclideanSpace ℝ ι) :
    variance (∑ i, t i • X i) freeSource = ∑ i, variance (X i) freeSource * t i ^ 2 := by
  rw [variance_sum (fun i => (hh i).const_smul (t i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_smul_left,covariance_smul_right,covariance_self (hh i).aemeasurable]
    ring
  · intro j _ hj
    rw [covariance_smul_left,covariance_smul_right,ho hj.symm,mul_zero,mul_zero]
  · simp

theorem linear_char {Y : FreeSample → ℝ} (hy : LinearNoise Y) (t : ℝ) :
    charFun (freeSource.map Y) t =
      Complex.exp (-(variance Y freeSource : ℂ) * (t:ℂ)^2/2) := by
  rw [hy.gaussian,charFun_gaussianReal,Real.coe_toNNReal _ (variance_nonneg _ _)]
  congr 1
  push_cast
  ring

theorem orthogonal_independent (hm : ∀ i, Measurable (X i))
    (hh : ∀ i, MemLp (X i) 2 freeSource) (hl : ∀ i, LinearNoise (X i))
    (ho : Pairwise (fun i j => covariance (X i) (X j) freeSource = 0)) :
    iIndepFun X freeSource := by
  apply (iIndepFun_iff_charFun_pi (fun i => (hm i).aemeasurable)).mpr
  intro t
  rw [char_combo hm,linear_char (LinearNoise.sum _ _ (fun i => (hl i).smul (t i))),
    orthogonal_variance hh ho]
  simp_rw [fun i => linear_char (hl i) (t i)]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_one,one_pow,mul_one,← Finset.sum_neg_distrib,Finset.sum_div,neg_mul]

theorem independent_increments (A : SmoothBasis) (s t : ι → ℝ) (h : ∀ i, s i ≤ t i)
    (hd : Pairwise (fun i j => t i ≤ s j ∨ t j ≤ s i)) :
    iIndepFun (fun i => radial A (t i) - radial A (s i)) freeSource := by
  refine orthogonal_independent (fun i => (radial_meas A _).sub (radial_meas A _))
    (fun i => (radial_memLp A _).sub (radial_memLp A _))
    (fun i => (radial_linear A _).sub (radial_linear A _)) ?_
  intro i j hij
  rcases hd hij with h'|h'
  · exact separated_cov A (h i) h' (h j)
  rw [covariance_comm]
  exact separated_cov A (h j) h' (h i)

end DiskDet.DiameterGreen
