import DiskDet.StripCutPair

/-! At each rational time the centered half has the drifted Brownian continuation conditioned below its barrier. -/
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

variable {G H : Motion → ℝ≥0∞}

theorem aligned {q : ℚ} (hq : 0 ≤ q) : ∃ᶠ n in atTop, ∃ k, time n k = (q:ℝ) := by
  apply frequently_atTop.mpr
  intro N
  have h : N+1 ≤ (N+1)*q.den := Nat.le_mul_of_pos_right _ q.den_pos
  refine ⟨(N+1)*q.den-1,by omega,(N+1)*q.num.toNat,?_⟩
  have he : (((N+1)*q.den-1 : ℕ):ℝ)+1 = ((N:ℝ)+1)*q.den := by
    exact_mod_cast (show (N+1)*q.den-1+1 = (N+1)*q.den by omega)
  rw [time,he,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← Int.cast_natCast (n := q.num.toNat),
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq),Rat.cast_def]
  exact mul_div_mul_left _ _ (by positivity)

theorem rational_resample (ha : a ∈ Ioo (0:ℝ) 2) {q : ℚ} (hq : 0 ≤ q)
    (hm : Measurable H) (hc : Continuous (fun f => (H f).toReal)) (hh : ∀ f, H f ≤ 1)
    (hgm : Measurable G) (hgc : Continuous (fun f => (G f).toReal)) (hg : ∀ f, G f ≤ 1) :
    (∫ f, settled A a q (pair q H G) 1 f ∂(rightLaw A ha).toMeasure) =
      ∫ f, settled A a q (H ∘ history q) G f ∂(rightLaw A ha).toMeasure := by
  have hp (f) : pair q H G f ≤ 1 := mul_le_one' (hh _) (hg _)
  have h₁ := pay_limit A ha q (pair_meas _ hm hgm) (pair_cont _ hc hgc) hp
    (G := 1) measurable_const (fun _ => le_rfl)
  have h₂ := pay_limit A ha q (H := H ∘ history q) (hm.comp (history_meas _))
    (hc.comp (history_cont _)) (fun _ => hh _) hgm hg
  apply tendsto_nhds_unique_of_frequently_eq h₁ h₂
  refine (aligned hq).mono ?_
  rintro n ⟨k,hk⟩
  simp only [← hk]
  exact congrArg ENNReal.toReal (pay_eq A ha n k hm hgm)

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
