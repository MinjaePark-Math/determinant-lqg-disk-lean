import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.DirichletZeta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphic dependence of the conformal spectral series -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.analytic : AnalyticOnNhd ℂ S.zeta {s | 1 < s.re} := by
  intro s hs
  change 1 < s.re at hs
  obtain ⟨a,ha,ha'⟩ := exists_between hs
  obtain ⟨b,hb⟩ := exists_gt s.re
  let U : Set ℂ := {z | a < z.re ∧ z.re < b}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  let f (i : ℕ) (z : ℂ) := (S.eigen i : ℂ)^(-z)
  have ht := (S.negative_powers ha).add (S.negative_powers (hs.trans hb))
  have hu : TendstoUniformlyOn (fun t : Finset ℕ => fun z => ∑ i ∈ t, f i z) S.zeta atTop U := by
    refine tendstoUniformlyOn_tsum (f := f) ht ?_
    intro i z hz
    dsimp [f]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (S.pos i),Complex.neg_re]
    have hp := S.pos i
    rcases le_total 1 (S.eigen i) with h|h
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg hz.1.le))
        (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge hp h (neg_le_neg hz.2.le))
  have hd : DifferentiableOn ℂ S.zeta U := by
    refine hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun t => ?_) ho
    apply Differentiable.differentiableOn
    apply Differentiable.fun_sum
    intro i _
    exact differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (S.pos i).ne'))
  exact hd.analyticOnNhd ho s ⟨ha',hb⟩

end DiskDet.Sobolev.Spectral

