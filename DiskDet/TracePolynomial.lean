import DiskDet.HeatPolynomial

/-! # The weighted polynomial moments are measurable without a choice of measurable eigenbasis -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Polynomial
variable {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)

def mu (a : ℝ) (i : ℕ) := ((system (ray hf a)).eigen i)⁻¹

theorem mu_pos (a : ℝ) (i : ℕ) : 0 < mu hf a i :=
  inv_pos.mpr ((system (ray hf a)).pos i)

def polyTerm (q : ℝ[X]) (a : ℝ) (i : ℕ) :=
  q.eval (mu hf a i) * (mu hf a i)^2 * heatWeight hf a i

theorem poly_measurable (q : ℝ[X]) :
    ∃ F : ℝ → ℝ, Measurable F ∧ ∀ a, HasSum (polyTerm hf q a) (F a) := by
  induction q using Polynomial.induction_on' with
  | add q r ih ik =>
    obtain ⟨F,hf',hs⟩ := ih
    obtain ⟨G,hg',ht⟩ := ik
    refine ⟨fun a => F a + G a,hf'.add hg',fun a => ?_⟩
    apply ((hs a).add (ht a)).congr_fun
    intro i
    simp only [polyTerm,eval_add,add_mul]
  | monomial n c =>
    have hn : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨fun a => c * insertion hf ((n:ℝ)+2) a,
      measurable_const.mul (insertion_monotone hf hn).measurable,fun a => ?_⟩
    let S := system (ray hf a)
    refine (((S.weighted_sum hf hn).hasSum).mul_left c).congr_fun fun i => ?_
    unfold polyTerm
    rw [eval_monomial,Real.rpow_neg (S.pos i).le,← Real.inv_rpow (S.pos i).le,
      Real.rpow_add (inv_pos.mpr (S.pos i)),Real.rpow_natCast,Real.rpow_two]
    change _ = c * ((mu hf a i ^ n * mu hf a i ^ 2) * heatWeight hf a i)
    ring

theorem profile_eq (t a : ℝ) (i : ℕ) :
    profile t (mu hf a i) * (mu hf a i)^2 =
      Real.exp (-(system (ray hf a)).eigen i * t) := by
  have hp := (system (ray hf a)).pos i
  unfold profile mu
  rw [inv_inv]
  field_simp

end DiskDet.Sobolev.Spectral

