import DiskDet.BarrierStability

/-! # Exact mixed second moments of the surviving densities -/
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

def rays (z y : Boundary) (p : Bool × ℕ) := V p.2 (if p.1 then z else y)
def accepted (b : ℝ) (l : ℕ) (u : Bool × ℕ → ℝ) :=
  (∀ k ≥ l, u (true,k) ≤ b * scale k) ∧ (∀ k ≥ l, u (false,k) ≤ b * scale k)
def checkBoth (b : ℝ) (l : ℕ) (u : Bool × ℕ → ℝ) : ℝ≥0∞ := if accepted b l u then 1 else 0

theorem check_meas (b : ℝ) (l : ℕ) : Measurable (checkBoth b l) := by
  have h (i : Bool) : MeasurableSet {u : Bool × ℕ → ℝ | ∀ k ≥ l, u (i,k) ≤ b * scale k} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) measurable_const
  exact Measurable.ite ((h true).inter (h false)) measurable_const measurable_const

def passed (a b : ℝ) (l : ℕ) (z y : Boundary) (v w : ℂ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  if pass a b l v w x z ∧ pass a b l v w x y then 1 else 0

theorem passed_meas (a b : ℝ) (l : ℕ) (z y : Boundary) (v w : ℂ) :
    Measurable (passed a b l z y v w) := by
  have h (u : Boundary) : MeasurableSet {x | pass a b l v w x u} := by
    simp only [pass,setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (((slice (Xmeas k) u).add measurable_const).add measurable_const) measurable_const
  exact Measurable.ite ((h z).inter (h y)) measurable_const measurable_const

theorem insert_weight (n : ℕ) (z : Boundary) (a : ℝ) (x : ℕ → ℝ) :
    insertion (V n z) (a/2) x = ENNReal.ofReal (W a n x z) := by
  rw [insertion,tilt,diag,Weq]
  change ENNReal.ofReal (Real.exp (-(a/2) * -X n x z - _)) = _
  congr 2
  ring

theorem mixed_formula (a b : ℝ) (l n m : ℕ) (z y : Boundary) :
    (∫⁻ x, G a b l n x z * G a b l m x y ∂Pstd) =
      ENNReal.ofReal (Real.exp ((a/2)^2 * K (V n z) (V m y))) *
        ∫⁻ x, passed a b l z y (V n z) (V m y) x ∂Pstd := by
  have h := two_insert (rays z y) (V n z) (V m y) (a/2) (check_meas b l)
  have h1 (x) : insertion (V n z) (a/2) x * (insertion (V m y) (a/2) x *
      checkBoth b l (readAt (rays z y) x)) = G a b l n x z * G a b l m x y := by
    have he : accepted b l (readAt (rays z y) x) ↔ keep b l x z ∧ keep b l x y := by rfl
    rw [insert_weight,insert_weight,checkBoth,if_congr he rfl rfl]
    by_cases hz : keep b l x z <;> by_cases hy : keep b l x y <;> simp [G,hz,hy]
  have h2 (x) : checkBoth b l (readAt (rays z y) x +
      drift (rays z y) (V m y) (a/2) + drift (rays z y) (V n z) (a/2)) =
      passed a b l z y (V n z) (V m y) x := by
    unfold passed
    simp only [pass_swap a b l (V n z).val (V m y).val]
    unfold checkBoth
    apply if_congr _ rfl rfl
    exact Iff.rfl
  simp_rw [h1,h2] at h
  exact h

end Barrier

end Chart
end DiskDet.Sobolev

