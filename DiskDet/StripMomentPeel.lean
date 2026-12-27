import DiskDet.StripScalarStep

/-! Removing the last observation in the earlier set for both processes. -/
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

theorem earlier_insert (hu : u ∉ S) (hs : Past S u) (hu' : 0 < u)
    (p : ℝ → ℝ) (f : Motion) :
    earlier (insert u S) p (history u f) = earlier (insert u S) p f := by
  have he (g : Motion) : earlier (insert u S) p g = weight (p u) 0 (g u) * earlier S p g :=
    Finset.prod_insert hu
  rw [he,he,earlier_hist hs,hist_eval hu'.le]

theorem scalar_next (h : u ∉ S) (hs : Past S u) (hu : 0 < u)
    (p : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 < t) (b : ℝ) :
    scalar A (insert u S) p c b (u+t) =
      ENNReal.ofReal (linear c b t) *
        scalar A S p (p u + c/scale c t) (b/scale c t) u := by
  have he := scalar_cond A hc ht hu.le (earlier_meas (insert u S) p) b
  simp only [earlier_insert h hs hu] at he
  refine he.trans ?_
  congr 1
  apply lintegral_congr
  intro f
  rw [earlier,Finset.prod_insert h,mul_comm (weight _ _ _),mul_assoc,weight_add]
  rfl

theorem left_next (ha : a ∈ Ioo (0:ℝ) 2) (h : u ∉ S) (hs : Past S u) (hu : 0 < u)
    (p : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 < t) (hb : 0 < b) :
    left A ha (insert u S) p c b (u+t) =
      ENNReal.ofReal (step (drift a) c b t) *
        left A ha S p (p u + c/scale c t) (b/scale c t) u := by
  have he := history_step A ha hb hc ht hu (earlier_meas (insert u S) p)
  simp only [earlier_insert h hs hu] at he
  refine he.trans ?_
  congr 1
  apply lintegral_congr
  intro f
  rw [earlier,Finset.prod_insert h,mul_comm (weight _ _ _),mul_assoc,obs_add]
  rfl

theorem right_next (h : u ∉ S) (hs : Past S u) (hu : 0 < u)
    (p : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 < t) (b d : ℝ) :
    right A (insert u S) p d c b (u+t) =
      ENNReal.ofReal (step d c b t) *
        right A S p d (p u + c/scale c t) (b/scale c t) u := by
  have he : exp (-d^2*(u+t)/4) = exp (-d^2*t/4) * exp (-d^2*u/4) := by
    rw [← exp_add]
    congr 1
    ring
  rw [right,right,scalar_next A h hs hu p hc ht,scalar_next A h hs hu p hc ht,
    he,step,← prefactor_linear,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (linear_pos hc ht _).le,
    ENNReal.ofReal_pow (linear_pos hc ht _).le,mul_pow,zero_div]
  ac_rfl

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
