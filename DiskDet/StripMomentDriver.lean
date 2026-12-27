import DiskDet.StripMomentShift

/-! Squared radii on the actual three-dimensional driver have the factored exponential moments. -/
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

open Reconstruct

def coordinate (a : ℝ) := plus ∘ origin A a

theorem coordinate_meas (a : ℝ) : Measurable (coordinate A a) :=
  plus_meas.comp (origin_meas _ _)

theorem coord_eval (a : ℝ) (ω : Ω) (s : ℝ) :
    coordinate A a ω s = path A ω |s| - drift a * |s| := by
  simp only [coordinate,Function.comp_apply,plus,origin,height,ContinuousMap.coe_mk,abs_abs]

theorem driver_square (a t : ℝ) (ω : TripleSample) :
    (plus (normPath (drift a) (liftPath A ω)) t)^2 =
    (coordinate A (-a) ω.1 t)^2 +
      ((coordinate A 2 ω.2.1 t)^2 + (coordinate A 2 ω.2.2 t)^2) := by
  change (-√((path A ω.1 |t| + drift a * abs |t|)^2 +
    (path A ω.2.1 |t|)^2 + (path A ω.2.2 |t|)^2))^2 = _
  rw [neg_sq,Real.sq_sqrt (by positivity),abs_abs,coord_eval,coord_eval,coord_eval,
    drift_neg,drift_zero]
  ring

def entry (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) := earlier S p ∘ coordinate A a

theorem entry_meas (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) : Measurable (entry A S p a) :=
  (earlier_meas S p).comp (coordinate_meas _ _)

theorem entry_eq (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) (ω : TripleSample) :
    earlier S p (plus (normPath (drift a) (liftPath A ω))) =
      entry A S p (-a) ω.1 * (entry A S p 2 ω.2.1 * entry A S p 2 ω.2.2) := by
  simp only [entry,Function.comp_apply,earlier,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  simp only [weight,quad,driver_square,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem single_eq (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) :
    single A a S p = ∫⁻ ω, entry A S p a ω ∂freeSource :=
  lintegral_map (earlier_meas _ _) (coordinate_meas _ _)

theorem norm_laplace (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) :
    (∫⁻ f, earlier S p f ∂(normHalf A a).toMeasure) =
      single A (-a) S p * (single A 2 S p)^2 := by
  have hm := earlier_meas S p
  have hx := entry_meas A S p 2
  have hy : Measurable (fun ω : Ω × Ω => entry A S p 2 ω.1 * entry A S p 2 ω.2) :=
    (hx.comp measurable_fst).mul (hx.comp measurable_snd)
  rw [normHalf,ProbabilityMeasure.coe_mk,normLaw,driver,lintegral_map hm plus_meas,
    lintegral_map (show Measurable (fun f => earlier S p (plus f)) from hm.comp plus_meas)
      (norm_meas _),
    lintegral_map (show Measurable (fun w => earlier S p (plus (normPath (drift a) w))) from
      (hm.comp plus_meas).comp (norm_meas _)) (lift_meas A)]
  simp only [entry_eq,tripleLaw,single_eq,sq]
  rw [lintegral_prod_mul (entry_meas A S p (-a)).aemeasurable hy.aemeasurable,
    lintegral_prod_mul hx.aemeasurable hx.aemeasurable]

theorem radial_laplace (ha : a ∈ Ioo (0:ℝ) 2) (hp : ∀ s, 0 ≤ p s) (hs : ∀ s ∈ S, 0 < s) :
    (∫⁻ f, earlier S p f ∂(rightLaw A ha).toMeasure) =
      ∫⁻ f, earlier S p f ∂(normHalf A a).toMeasure :=
  (product_laplace A ha hp hs).trans (norm_laplace A S p a).symm

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
