import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact
import DiskDet.SobolevInjection
import DiskDet.DiskTorus
import DiskDet.SobolevBasis
import DiskDet.SpectralHeat

/-! # Spectral gap and exponential decay of the conformal disk heat trace -/
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open scoped ContDiff
open Asymptotics
variable {σ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} (S : System hσ)

theorem System.gap : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ S.eigen i := by
  refine ⟨(‖resolvent hσ‖ + 1)⁻¹,by positivity,fun i => ?_⟩
  have h := (resolvent hσ).le_opNorm (S.basis i)
  rw [S.equation,norm_smul,S.basis.orthonormal.1,mul_one,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (S.pos i))] at h
  rw [inv_le_comm₀ (by positivity) (S.pos i)]
  linarith

theorem System.heat_continuous : ContinuousOn S.heatC (Ioi 0) := by
  intro t ht
  obtain ⟨u,hu,hut⟩ := exists_between (show 0 < t from ht)
  have hc : ContinuousOn S.heat (Ioi u) := by
    refine continuousOn_tsum (f := fun i x => Real.exp (-S.eigen i * x))
      (fun _ => by fun_prop) (S.heat_series hu).summable ?_
    intro i x hx
    rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_of_lt hx) (neg_nonpos.mpr (S.pos i).le)
  exact (Complex.continuous_ofReal.continuousAt.comp
    (hc.continuousAt (isOpen_Ioi.mem_nhds hut))).continuousWithinAt

theorem System.heat_decay : ∃ a : ℝ, 0 < a ∧
    S.heatC =O[atTop] (fun t => Real.exp (-a * t)) := by
  obtain ⟨a,ha,hg⟩ := S.gap
  refine ⟨a,ha,isBigO_iff.mpr ⟨S.heat 1 * Real.exp a,?_⟩⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hp := S.heat_series (show 0 < t by linarith)
  have hq := (S.heat_series one_pos).mul_right (Real.exp a * Real.exp (-a*t))
  rw [System.heatC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (hp.nonneg (fun _ => (Real.exp_pos _).le)),Real.norm_eq_abs,Real.abs_exp,mul_assoc]
  apply hasSum_le _ hp hq
  intro i
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [hg i]

end DiskDet.Sobolev.Spectral

