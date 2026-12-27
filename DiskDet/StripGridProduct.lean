import DiskDet.StripGridSides

/-! The weighted path tests factor at each lattice spacing without division by a small probability. -/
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

def together (F G : Motion → ℝ≥0∞) (g : Motion) := F (plus g) * G (minus g)

theorem together_meas {F G : Motion → ℝ≥0∞} (hf : Measurable F) (hg : Measurable G) :
    Measurable (together F G) := (hf.comp plus_meas).mul (hg.comp minus_meas)

theorem record_test (n : ℕ) (F G : Motion → ℝ≥0∞) (g : Motion) :
    (record n).indicator (together F G) g =
      (future n).indicator F (plus g) * (past n).indicator G (minus g) := by
  by_cases h : plus g ∈ future n <;> by_cases k : minus g ∈ past n <;>
    simp [Set.indicator,sides_iff,h,k,together]

def rightTest (a : ℝ) (n : ℕ) (F : Motion → ℝ≥0∞) :=
  ∫⁻ g, (future n).indicator F g ∂freeSource.map (plus ∘ origin A a)

def leftTest (a : ℝ) (n : ℕ) (G : Motion → ℝ≥0∞) :=
  ∫⁻ g, (past n).indicator G g ∂freeSource.map (minus ∘ origin A a)

theorem total_product (a : ℝ) (n : ℕ) {F G : Motion → ℝ≥0∞}
    (hf : Measurable F) (hg : Measurable G) :
    total A a n (together F G) =
      (places n).card * (rightTest A a n F * leftTest A a n G) := by
  have h₁ := plus_meas.comp (origin_meas A a)
  have h₂ := minus_meas.comp (origin_meas A a)
  have hi := (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).mp
    (origin_halves A a)
  have hm := hf.indicator (future_meas n)
  have hk := hg.indicator (past_meas n)
  have hx : Measurable (fun z : Motion × Motion =>
      (future n).indicator F z.1 * (past n).indicator G z.2) :=
    (hm.comp measurable_fst).mul (hk.comp measurable_snd)
  rw [total_eq A a n (together_meas hf hg),rightTest,leftTest,
    ← lintegral_prod_mul hm.aemeasurable hk.aemeasurable,← hi,lintegral_map hx (h₁.prodMk h₂)]
  simp only [localMass,record_test,Function.comp_apply]

theorem total_cross (a : ℝ) (n : ℕ) {F G : Motion → ℝ≥0∞}
    (hf : Measurable F) (hg : Measurable G) :
    total A a n (together F G) * total A a n (together 1 1) =
      total A a n (together F 1) * total A a n (together 1 G) := by
  have hm : Measurable (1 : Motion → ℝ≥0∞) := measurable_const
  rw [total_product A a n hf hg,total_product A a n hm hm,total_product A a n hf hm,
    total_product A a n hm hg]
  ac_rfl

end Contest
end DiskDet.DiameterGreen.Grid
