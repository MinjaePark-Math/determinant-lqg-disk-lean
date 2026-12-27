import DiskDet.BarrierRooting

/-! # Off-diagonal limits of truncated two-point expectations -/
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

open scoped Classical

theorem passed_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, passed a b l z y (V (s i) z) (V (t i) y) x ∂Pstd)
      atTop (𝓝 (∫⁻ x, passed a b l z y z.val y.val x ∂Pstd)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun i => passed_meas a b l z y _ _) ?_ (by simp) ?_
  · intro i
    apply ae_of_all
    intro x
    unfold passed
    split <;> simp
  filter_upwards [pass_stable ha hab l h hs ht,pass_stable ha hab l h.symm ht hs] with x hz hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hz,hy] with i hiz hiy
  have he := (pass_swap a b l (V (s i) z) (V (t i) y) x y).trans
    (hiy.trans (pass_swap a b l y.val z.val x y))
  unfold passed
  exact if_congr (and_congr hiz he).symm rfl rfl

def correlation (a b : ℝ) (l : ℕ) (z y : Boundary) :=
  ENNReal.ofReal (Real.exp ((a/2)^2 * K z.val y.val)) *
    ∫⁻ x, passed a b l z y z.val y.val x ∂Pstd

theorem correlation_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (l : ℕ)
    {z y : Boundary} (h : z ≠ y) {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => ∫⁻ x, G a b l (s i) x z * G a b l (t i) x y ∂Pstd)
      atTop (𝓝 (correlation a b l z y)) := by
  simp_rw [mixed_formula]
  have he := ENNReal.tendsto_ofReal (((k_tendsto hs ht h).const_mul ((a/2)^2)).rexp)
  exact ENNReal.Tendsto.mul he (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (passed_limit ha hab l h hs ht) (Or.inr ENNReal.ofReal_ne_top)

end Barrier

end Chart
end DiskDet.Sobolev

