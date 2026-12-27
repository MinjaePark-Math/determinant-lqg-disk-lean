import DiskDet.StripMomentRecursion

/-! Moving the first coordinate of the Gaussian product by the deterministic radial drift. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)


local notation "Ω" => FreeSample
variable {a r : ℝ}

namespace Contest
variable {H : ℝ → ℝ} {i j : ℤ} {n : ℕ} {T R : ℝ}


open Direction

namespace Crossing
variable {f : Motion} {d x t : ℝ} {k l : ℕ}

namespace Transfer
variable {b c u v : ℝ}

namespace Moments
variable {S : Finset ℝ} {p : ℝ → ℝ}

theorem drift_neg (a : ℝ) : drift (-a) = -drift a := by
  unfold drift
  rw [div_neg,neg_div]
  ring

def single (a : ℝ) (S : Finset ℝ) (p : ℝ → ℝ) :=
  ∫⁻ f, earlier S p f ∂process A a

theorem plain_insert (h : t ∉ S) (p : ℝ → ℝ) :
    single A 2 (insert t S) p = scalar A S p (p t) 0 t := by
  apply lintegral_congr
  intro f
  rw [earlier,Finset.prod_insert h,mul_comm]
  rfl

theorem weighted_insert (a : ℝ) (h : t ∉ S) (p : ℝ → ℝ) (f : Motion) :
    Mirror.factor (drift (-a)) t (f t) * earlier (insert t S) p f =
      ENNReal.ofReal (exp (-drift a ^ 2*t/4)) *
        (earlier S p f * weight (p t) (drift a) (f t)) := by
  have he : earlier (insert t S) p f = weight (p t) 0 (f t) * earlier S p f := Finset.prod_insert h
  rw [he,← mul_assoc,mul_comm (earlier S p f),← mul_assoc,Mirror.factor,drift_neg,
    weight,weight,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
  congr 3
  unfold quad
  ring

theorem shifted_insert (a : ℝ) (ht : 0 < t) (hs : Past S t) (h : t ∉ S) (p : ℝ → ℝ) :
    single A (-a) (insert t S) p = ENNReal.ofReal (exp (-drift a ^ 2*t/4)) *
      scalar A S p (p t) (drift a) t := by
  have he := Mirror.prefix_tilt A (-a) ht.le (earlier_meas (insert t S) p)
  simp only [earlier_insert h hs ht,weighted_insert a h p] at he
  refine he.trans ?_
  exact lintegral_const_mul _
    (show Measurable (fun f : Motion => earlier S p f * weight (p t) (drift a) (f t)) from
      (earlier_meas _ _).mul ((weight_meas _ _).comp (continuous_eval_const _).measurable))

theorem product_laplace (ha : a ∈ Ioo (0:ℝ) 2) (hp : ∀ s, 0 ≤ p s)
    (hs : ∀ s ∈ S, 0 < s) :
    (∫⁻ f, earlier S p f ∂(rightLaw A ha).toMeasure) =
      single A (-a) S p * (single A 2 S p)^2 := by
  induction S using Finset.induction_on_max with
  | h0 => simp [single,earlier]
  | step t T h _ =>
    have ht := hs t (Finset.mem_insert_self _ _)
    have hT : Past T t := fun s g => ⟨hs s (Finset.mem_insert_of_mem g),h s g⟩
    have hn : t ∉ T := fun g => lt_irrefl _ (h t g)
    rw [← left_last A ha ht hn,moment_recursion A ha hp hT ht (hp t) (drift_pos ha) le_rfl,
      shifted_insert A a ht hT hn,plain_insert A hn,right,mul_assoc]

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
