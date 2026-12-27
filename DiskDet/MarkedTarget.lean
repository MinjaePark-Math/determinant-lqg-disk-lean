import DiskDet.MarkedIntegral

/-! The specific equilateral triple of the three-point chart in the paper. -/
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace DiskDet.MarkedChart
open Sobolev MobiusChart UniformEmbedding
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

def root (j : ℕ) := Complex.exp ((2 * Real.pi * (j : ℝ) / 3 : ℝ) * (I : ℂ))

theorem root_norm (j : ℕ) : ‖root j‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem root_zero : root 0 = 1 := by simp [root]

theorem root_one : 0 < (root 1).im := by
  simp only [root,exp_im,mul_im,Complex.ofReal_im,Complex.ofReal_re,
    I_re,I_im,zero_mul,add_zero,mul_one,Nat.cast_one]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

theorem root_two : (root 2).im < 0 := by
  simp only [root,exp_im,mul_im,ofReal_im,ofReal_re,I_re,I_im,zero_mul,add_zero,mul_one,
    Nat.cast_ofNat]
  apply mul_neg_of_pos_of_neg (Real.exp_pos _)
  rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,Real.sin_add_pi]
  exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

theorem real_first (w : ℂ) :
    (cayley 1 w).re = -(2*w.im) / normSq (1-w) := by
  simp only [cayley,I_mul_re,div_im,one_re,one_im,add_re,add_im,sub_re,sub_im]
  ring

theorem one_ne : (1 : ℂ) ≠ root 1 := by
  intro h
  have e := root_one
  rw [← h,one_im] at e
  exact lt_irrefl _ e

theorem two_ne : (1 : ℂ) ≠ root 2 := by
  intro h
  have e := root_two
  rw [← h,one_im] at e
  exact lt_irrefl _ e

def target : Triple := by
  refine ⟨(root 0,root 1,root 2),root_norm _,root_norm _,root_norm _,?_,?_,?_⟩
  · simpa only [root_zero] using one_ne
  · simpa only [root_zero] using two_ne
  · simp only [root_zero,real_first]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos two_pos root_one))
      (normSq_pos.mpr (sub_ne_zero.mpr one_ne))).trans
        (div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg two_pos root_two))
          (normSq_pos.mpr (sub_ne_zero.mpr two_ne)))

theorem put_at_roots (p : Triple) :
    coords (transport (between target p) (marks p)) = (root 0,root 1,root 2) := by
  rw [positions]
  rfl

theorem three_point_haar (M : Measure Chart) [M.IsHaarMeasure] (h : H0)
    (ν : Measure Boundary) [IsFiniteMeasure ν] [NoAtoms ν] (hν : ν ≠ 0)
    {F : Observation → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ c, ∫⁻ w, F (Chart.change h c,ν.map c.move,marks (order target w))
      ∂iid (ν.map c.move) ∂M) =
    ∫⁻ w, ∫⁻ c, F (observeAt (recenter h ν (order target w) target).1
      (recenter h ν (order target w) target).2 (marks target) c) ∂M ∂iid ν :=
  sample_haar h ν target hF hν M

end DiskDet.MarkedChart
