import DiskDet.ChaosSmallMass

/-! # A summable bound for any negative moment -/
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

open DiskDet.GaussianDistance

def chargeAt (c r : ℝ) (k : ℕ) := ex (Real.log (c * (1/2)) * (-r) + r*k)

theorem charge_bound {c r X : ℝ} (hc : 0 < c) (hr : 0 < r)
    {M : ℝ≥0∞} (hfin : M ≠ ⊤) (hX : c*M.toReal ≤ X)
    (k : ℕ) (hk : threshold k ≤ M) : ENNReal.ofReal (X ^ (-r)) ≤ chargeAt c r k := by
  rw [threshold_real,ENNReal.ofReal_le_iff_le_toReal hfin] at hk
  have hv : c * (1/2) * Real.exp (-(k:ℝ)) ≤ X := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk hc.le).trans hX
  apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
    (by positivity) hv (neg_nonpos.mpr hr.le))).trans
  rw [Real.rpow_def_of_pos (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_exp,chargeAt,ex]
  exact le_of_eq (by congr 2; ring)

def layerCost (C : (ℕ → ℝ) → FiniteMeasure Boundary) (c r : ℝ) (k : ℕ) :=
  (event C k).indicator (fun _ => chargeAt c r (k+1))

theorem power_majorant {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {C : (ℕ → ℝ) → FiniteMeasure Boundary} (x : ℕ → ℝ) {X : ℝ}
    (hp : 0 < (C x : Measure Boundary) univ)
    (hX : c*(C x : Measure Boundary).real univ ≤ X) :
    ENNReal.ofReal (X ^ (-r)) ≤ chargeAt c r 0 + ∑' k, layerCost C c r k x := by
  classical
  have h : ∃ k, threshold k ≤ (C x : Measure Boundary) univ :=
    ((threshold_zero.eventually (gt_mem_nhds hp)).mono fun _ h => le_of_lt h).exists
  have hb := charge_bound hc hr (measure_ne_top _ _) hX _ (Nat.find_spec h)
  cases he : Nat.find h with
  | zero =>
    rw [he] at hb
    exact le_add_right hb
  | succ k =>
    have hx : x ∈ event C k := lt_of_not_ge (Nat.find_min h (by omega : k < Nat.find h))
    rw [he] at hb
    apply le_add_left
    apply le_trans _ (ENNReal.le_tsum (f := fun j => layerCost C c r j x) k)
    rw [layerCost,indicator_of_mem hx]
    exact hb

theorem layer_mean {C : (ℕ → ℝ) → FiniteMeasure Boundary}
    (hm : Measurable (fun x => (C x : Measure Boundary))) (c r : ℝ)
    {H : ℝ≥0∞} (hH : H ≠ ⊤) (hb : ∀ k, Pstd (event C k) ≤ H * ex (-(r+1) * k)) :
    (∫⁻ x, (∑' k, layerCost C c r k x) ∂Pstd) ≠ ⊤ := by
  let u := Real.log (c * (1/2)) * (-r) + r + 1
  have h (k) : (∫⁻ x, layerCost C c r k x ∂Pstd) ≤ H * ex (u - 1 * scale k) := by
    rw [layerCost,lintegral_indicator (event_meas hm k),setLIntegral_const]
    apply (mul_le_mul_left' (hb k) _).trans
    rw [mul_left_comm,chargeAt,← ex_add]
    apply mul_le_mul_left'
    apply ex_mono
    unfold u scale
    push_cast
    linarith
  have hi (k) : Measurable (layerCost C c r k) := measurable_const.indicator (event_meas hm k)
  rw [lintegral_tsum (fun k => (hi k).aemeasurable)]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hH (series zero_lt_one u)

end LowerTail

end Barrier

end Chart
end DiskDet.Sobolev


