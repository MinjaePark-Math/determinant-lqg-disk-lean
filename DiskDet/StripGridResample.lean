import DiskDet.StripConditionedCut

/-! An identity for conditional tests free of division by a vanishing survival probability. -/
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

variable {F : Motion × Motion → ℝ≥0∞}

def guard (a : ℝ) (n : ℕ) (t : ℝ) (p : Motion) := process A a (safe n (-p t))

theorem guard_meas (a : ℝ) (n : ℕ) (t : ℝ) : Measurable (guard A a n t) := by
  have h := integrate_meas A a n t (F := 1) measurable_const
  have he : guard A a n t = integrate A a n t 1 := by
    funext p
    rw [guard,integrate]
    simp
  exact he.symm ▸ h

theorem switch (a : ℝ) (n : ℕ) (t : ℝ) (hf : Measurable F) (p : Motion) :
    integrate A a n t (fun z => guard A a n t z.1 * F z) p =
      integrate A a n t (fun z => integrate A a n t F z.1) p := by
  change (∫⁻ g in safe n (-p t), guard A a n t p * F (p,g) ∂process A a) =
    ∫⁻ _ in safe n (-p t), integrate A a n t F p ∂process A a
  rw [lintegral_const_mul _ (show Measurable (fun g => F (p,g)) from
    hf.comp (measurable_const.prodMk measurable_id)),
    lintegral_const,Measure.restrict_apply_univ,mul_comm]
  rfl

theorem resample (ha : a ∈ Ioo (0:ℝ) 2) (n k : ℕ) (hf : Measurable F) :
    let t := time n k
    (∫⁻ g, guard A a n t (history t g) * F (splitAt t g) ∂(conditioned A ha n).toMeasure) =
      ∫⁻ g, integrate A a n t F (history t g) ∂(conditioned A ha n).toMeasure := by
  intro t
  have h₁ := conditioned_integral A ha n k (F := fun z => guard A a n t z.1 * F z)
    (((guard_meas A a n t).comp measurable_fst).mul hf)
  have h₂ := conditioned_integral A ha n k (F := fun z => integrate A a n t F z.1)
    ((integrate_meas A a n t hf).comp measurable_fst)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 1
  exact lintegral_congr (switch A a n t hf)

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
