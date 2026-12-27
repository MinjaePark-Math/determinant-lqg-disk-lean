import DiskDet.DoubleInsertion

/-! # Off-diagonal kernel limits and bounds for the deterministic drift -/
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

theorem V_top (z : Boundary) : Tendsto (fun n => (V n z).val) atTop (𝓝 z.val) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp R_top).mul_const z.val
  simp only [V,radialPoint_eq (Rpos _) (Rlt _)]
  simpa only [Complex.ofReal_one,one_mul,Function.comp_apply] using h

theorem neq_circle {z : ℂ} {y : Boundary} (h : z ≠ y.val) : 1 - z * conj y.val ≠ 0 := by
  have hy : conj y.val * y.val = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,y.property]
    norm_num
  intro he
  apply h
  calc
    z = z * (conj y.val * y.val) := by rw [hy,mul_one]
    _ = y.val := by rw [← mul_assoc,← sub_eq_zero.mp he,one_mul]

theorem k_tendsto {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    {z y : Boundary} (h : z ≠ y) :
    Tendsto (fun i => K (V (s i) z) (V (t i) y)) atTop (𝓝 (K z.val y.val)) := by
  have hn := neq_circle (y := y) (show z.val ≠ y.val from fun e => h (Subtype.ext e))
  have h1 := (V_top z).comp hs
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp ((V_top y).comp ht)
  exact ((tendsto_const_nhds.sub (h1.mul h2)).norm.log (norm_ne_zero_iff.mpr hn)).const_mul _

theorem k_interior (u : D) (y : Boundary) :
    Tendsto (fun i => K u (V i y)) atTop (𝓝 (K u y.val)) := by
  have hn : u.val ≠ y.val := by
    intro he
    have hu := mem_ball_zero_iff.mp u.property
    rw [he,y.property] at hu
    exact lt_irrefl _ hu
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp (V_top y)
  exact ((tendsto_const_nhds.sub (h2.const_mul u.val)).norm.log
    (norm_ne_zero_iff.mpr (neq_circle (y := y) hn))).const_mul _

def kernelBound (z y : Boundary) := -2 * Real.log ‖z.val - y.val‖ + 2 * Real.log 2

theorem k_distance {z y : Boundary} (h : z ≠ y) (n k : ℕ) :
    K (V n z) (V k y) ≤ kernelBound z y := by
  have hp : 0 < ‖z.val-y.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  have ht := k_upper (n := n) (k := k) (z := z) (y := y)
    (t := -Real.log ‖z.val-y.val‖) (by
      rw [neg_neg,Real.exp_log hp]
      linarith [(abs_le.mp (sep_triangle n k z y)).1,sep_scale n k z y])
  unfold kernelBound
  linarith

def shifted (a : ℝ) (v w : ℂ) (x : ℕ → ℝ) (z : Boundary) (k : ℕ) :=
  X k x z + a/2 * K (V k z) v + a/2 * K (V k z) w

theorem shift_limit (a : ℝ) (x : ℕ → ℝ) (z y u : Boundary) (k : ℕ)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => shifted a (V (s i) z) (V (t i) y) x u k) atTop
      (𝓝 (shifted a z.val y.val x u k)) :=
  (tendsto_const_nhds.add (((k_interior (V k u) z).comp hs).const_mul _)).add
    (((k_interior (V k u) y).comp ht).const_mul _)

end Barrier

end Chart
end DiskDet.Sobolev

