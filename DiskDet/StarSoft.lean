import DiskDet.StarArc

/-! # Removing the cutoff in the three-point weight -/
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

namespace Star

def soft (a : ℝ) (k : ℕ) (z : Boundary) := E (a^2/2 * A k root z)

theorem soft_meas (a : ℝ) (k : ℕ) : Measurable (soft a k) :=
  E_cont.measurable.comp (measurable_const.mul (cont_slice k root).measurable)

theorem soft_eq (a : ℝ) (k : ℕ) (z : Boundary) :
    soft a k z = ENNReal.ofReal (max (delta k) ‖1-z.val^3‖ ^ (-(a^2/2))) := by
  have he : soft a k z = ENNReal.ofReal ((dist3 k root z) ^ (-(a^2/2))) := by
    rw [soft,E,A,Real.rpow_def_of_pos (pos _ _ _)]
    congr 2
    ring
  simpa only [dist3,root,one_pow] using he

def softened (a : ℝ) (k : ℕ) (μ : FiniteMeasure Boundary) := ∫⁻ z, soft a k z ∂(μ : Measure Boundary)

theorem soften_limit (a : ℝ) (μ : FiniteMeasure Boundary) [NoAtoms (μ : Measure Boundary)]
    (hf : IsFiniteMeasure (Insert.rawLength a μ)) :
    Tendsto (fun k => softened a k μ) atTop (𝓝 (Insert.rawLength a μ univ)) := by
  have he : Insert.rawLength a μ univ = ∫⁻ z, Insert.jac a z ∂(μ : Measure Boundary) := by
    rw [Insert.rawLength,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [he]
  have h := Insert.three_null (Complex.isPrimitiveRoot_exp 3 (by decide)) (μ : Measure Boundary)
  apply tendsto_lintegral_of_dominated_convergence (Insert.jac a) (soft_meas a) _
    (he.symm.trans_ne (measure_ne_top _ _))
  · filter_upwards [h] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [Frostman.shrink.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))] with k hk
    rw [soft_eq,max_eq_right hk.le]
    rfl
  · intro k
    filter_upwards [h] with z hz
    rw [soft_eq,Insert.jac]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr hz) (le_max_right _ _) (neg_nonpos.mpr (by positivity)))

def test (a : ℝ) (k : ℕ) : BTest :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (Real.exp (a^2/2 * A k root z)).toNNReal,
      continuous_real_toNNReal.comp (continuous_const.mul (cont_slice k root)).rexp⟩

theorem soft_weak {ν : ℕ → FiniteMeasure Boundary} {μ : FiniteMeasure Boundary}
    (h : Tendsto ν atTop (𝓝 μ)) (a : ℝ) (k : ℕ) :
    Tendsto (fun i => softened a k (ν i)) atTop (𝓝 (softened a k μ)) :=
  FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h (test a k)

end Star

end Barrier

end Chart
end DiskDet.Sobolev

