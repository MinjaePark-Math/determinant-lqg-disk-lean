import DiskDet.FrostmanTrim
import DiskDet.EnergyKernel

/-! # Continuity of the radial kernel as an energy vector -/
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
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Barrier

namespace LowerTail

open Frostman

open Neumann

theorem V_cont (n : ℕ) : Continuous (V n) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z => (radialPoint (R n) z).val)
  simp_rw [radialPoint_eq (Rpos n) (Rlt n)]
  fun_prop

theorem kernel_cont (n : ℕ) (z : Boundary) :
    Continuous (fun y => K (V n y) (V n z)) := by
  have hc := continuous_subtype_val.comp (V_cont n)
  exact continuous_const.mul ((continuous_const.sub (hc.mul continuous_const)).norm.log
    (fun y => (sep_pos n n y z).ne'))

def vec (n : ℕ) (z : Boundary) := Neumann.kernel (V n z)

theorem vec_norm (n : ℕ) (z : Boundary) : ‖vec n z‖ ^ 2 = 2 * scale n := by
  rw [← real_inner_self_eq_norm_sq,vec,kernel_pairing,diag]

theorem vec_cont (n : ℕ) : Continuous (vec n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Continuous (fun y => ‖vec n y - vec n z‖ ^ 2) := by
    simp_rw [norm_sub_sq_real,vec_norm,vec,kernel_pairing]
    exact (continuous_const.sub (continuous_const.mul (kernel_cont n z))).add continuous_const
  have hs := (Real.continuous_sqrt.comp h).continuousAt (x := z)
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _),ContinuousAt] using hs

theorem vec_int (n : ℕ) (μ : Measure Boundary) [IsFiniteMeasure μ] :
    Integrable (vec n) μ := (vec_cont n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def center (n : ℕ) (μ : Measure Boundary) := ∫ z, vec n z ∂μ

theorem center_inner (n : ℕ) (μ : Measure Boundary) [IsFiniteMeasure μ] (v : Energy) :
    ⟪v,center n μ⟫_ℝ = ∫ z, ⟪v,vec n z⟫_ℝ ∂μ :=
  ((innerSL ℝ v).integral_comp_comm (vec_int n μ)).symm

theorem center_kernel (n : ℕ) (μ : Measure Boundary) [IsFiniteMeasure μ] (z : Boundary) :
    ⟪center n μ,vec n z⟫_ℝ = ∫ y, K (V n y) (V n z) ∂μ := by
  rw [real_inner_comm,center_inner]
  exact integral_congr_ae (ae_of_all _ fun _ => (real_inner_comm _ _).trans (kernel_pairing _ _))

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


