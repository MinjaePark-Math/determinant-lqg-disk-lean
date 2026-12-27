import DiskDet.StripDriftCut

/-! Disintegration of a grid-conditioned path at a deterministic grid time. -/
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

theorem split_meas (t : ℝ) : Measurable (splitAt t) :=
  (history_meas t).prodMk (restart_meas t)

theorem conditioned_split (ha : a ∈ Ioo (0:ℝ) 2) (n k : ℕ) :
    let t := time n k
    (conditioned A ha n).toMeasure.map (splitAt t) =
      (survival A a n)⁻¹ • (((process A a).map (history t)).prod
        (process A a)).restrict (through n t) := by
  intro t
  unfold conditioned
  simp only [ProbabilityMeasure.coe_mk,Measure.map_smul]
  rw [← split_product A a (time_nn n k),Measure.restrict_map (split_meas t)
    (through_meas _ _),through_eq]

def integrate (a : ℝ) (n : ℕ) (t : ℝ) (F : Motion × Motion → ℝ≥0∞) (p : Motion) :=
  ∫⁻ g in safe n (-p t), F (p,g) ∂process A a

theorem integrate_meas (a : ℝ) (n : ℕ) (t : ℝ) (hf : Measurable F) :
    Measurable (integrate A a n t F) := by
  have h := (hf.indicator (accept_meas n t)).lintegral_prod_right' (ν := process A a)
  have he : integrate A a n t F = (fun p => ∫⁻ g, (accept n t).indicator F (p,g)
      ∂process A a) := by
    funext p
    rw [integrate,← lintegral_indicator (safe_meas _ _)]
    rfl
  exact he.symm ▸ h

theorem integrate_eq (a : ℝ) (n : ℕ) (t : ℝ) (hf : Measurable F) :
    (∫⁻ z in through n t, F z ∂((process A a).map (history t)).prod (process A a)) =
    ∫⁻ p in safe n 0, integrate A a n t F p ∂(process A a).map (history t) := by
  rw [← lintegral_indicator (through_meas _ _),lintegral_prod _ (hf.indicator (through_meas n t)).aemeasurable,
    ← lintegral_indicator (safe_meas _ _)]
  apply lintegral_congr
  intro p
  by_cases h : p ∈ safe n 0
  · rw [Set.indicator_of_mem h,integrate,← lintegral_indicator (safe_meas _ _)]
    apply lintegral_congr
    intro g
    by_cases hg : g ∈ safe n (-p t)
    · rw [Set.indicator_of_mem (show (p,g) ∈ through n t from ⟨h,hg⟩),Set.indicator_of_mem hg]
    rw [Set.indicator_of_notMem (show (p,g) ∉ through n t from fun he => hg he.2),
      Set.indicator_of_notMem hg]
  rw [Set.indicator_of_notMem h]
  simp [through,Set.indicator,h]

theorem conditioned_integral (ha : a ∈ Ioo (0:ℝ) 2) (n k : ℕ) (hf : Measurable F) :
    let t := time n k
    (∫⁻ g, F (splitAt t g) ∂(conditioned A ha n).toMeasure) =
    (survival A a n)⁻¹ * ∫⁻ p in safe n 0, integrate A a n t F p ∂(process A a).map
      (history t) := by
  intro t
  rw [← lintegral_map hf (split_meas t),conditioned_split A ha n k,
    lintegral_smul_measure,smul_eq_mul,integrate_eq A a n t hf]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
