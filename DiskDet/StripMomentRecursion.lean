import DiskDet.StripMomentPeel

/-! The radial and three-coordinate recursions agree at every finite set of earlier times. -/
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

theorem right_empty (p : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 < t) (b d : ℝ) :
    right A ∅ p d c b t = ENNReal.ofReal (step d c b t) := by
  rw [right,scalar_empty A p hc ht,scalar_empty A p hc ht,step,← prefactor_linear,
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (linear_pos hc ht _).le,
    ENNReal.ofReal_pow (linear_pos hc ht _).le]

theorem moment_recursion (ha : a ∈ Ioo (0:ℝ) 2) (hp : ∀ s, 0 ≤ p s)
    (hs : Past S t) (ht : 0 < t) (hc : 0 ≤ c) (hb : 0 < b) (hl : b ≤ drift a) :
    left A ha S p c b t = right A S p (drift a) c b t := by
  induction S using Finset.induction_on_max generalizing c b t with
  | h0 =>
    rw [right_empty A p hc ht,← entrance_law A ha hb hc hl ht]
    simp only [left,earlier,Finset.prod_empty,one_mul,average]
  | step u S hu ih =>
    have hut := hs u (Finset.mem_insert_self _ _)
    have hgap := sub_pos.mpr hut.2
    have hsub : Past S u := fun s h =>
      ⟨(hs s (Finset.mem_insert_of_mem h)).1,hu s h⟩
    have hnot : u ∉ S := fun h => lt_irrefl _ (hu u h)
    have hz := scale_pos hc hgap.le
    have hh := ih hsub hut.1 (add_nonneg (hp u) (div_nonneg hc hz.le))
      (div_pos hb hz) ((div_le_self hb.le (scale_ge hc hgap.le)).trans hl)
    have he := left_next A ha hnot hsub hut.1 p hc hgap hb
    rw [hh,← right_next A hnot hsub hut.1 p hc hgap,add_sub_cancel] at he
    exact he

theorem terminal (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) (c : ℝ) :
    ∀ᵐ f ∂(rightLaw A ha).toMeasure, observable (drift a) c (drift a) (-f t) =
      weight c 0 (f t) := by
  filter_upwards [right_neg A ha ht] with f hf
  have hd := drift_pos ha
  have hw := (wave_pos hd (neg_pos.mpr hf)).ne'
  rw [observable,normalized,div_self hd.ne',one_mul,ratio,mul_div_cancel_right₀ _ hw,
    weight,quad,neg_sq,zero_mul,zero_div,add_zero]

theorem left_last (ha : a ∈ Ioo (0:ℝ) 2) (ht : 0 < t) (h : t ∉ S) (p : ℝ → ℝ) :
    left A ha S p (p t) (drift a) t =
      ∫⁻ f, earlier (insert t S) p f ∂(rightLaw A ha).toMeasure := by
  apply lintegral_congr_ae
  filter_upwards [terminal A ha ht (p t)] with f hf
  rw [hf,earlier,earlier,Finset.prod_insert h,mul_comm]

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
