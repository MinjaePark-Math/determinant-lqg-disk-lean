import DiskDet.StripRadialCriterion

/-! A deterministic grid maximum with a leftmost tie rule on the whole line. -/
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


def tick (n : ℕ) (i : ℤ) : ℝ := i / ((n:ℝ)+1)

theorem tick_zero (n : ℕ) : tick n 0 = 0 := by simp [tick]

theorem tick_one (n : ℕ) : tick n ((n:ℤ)+1) = 1 := by
  simp only [tick,Int.cast_add,Int.cast_natCast,Int.cast_one]
  exact div_self (by positivity)

theorem tick_add (n : ℕ) (i j : ℤ) : tick n (i+j) = tick n i + tick n j := by
  simp [tick,add_div]

theorem tick_neg (n : ℕ) (i : ℤ) : tick n (-i) = -tick n i := by simp [tick,neg_div]

theorem tick_strict (n : ℕ) : StrictMono (tick n) :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

def places (n : ℕ) : Finset ℤ := Finset.Icc 0 ((n:ℤ)+1)

theorem at_window : i ∈ places n ↔ tick n i ∈ Icc (0:ℝ) 1 := by
  rw [places,Finset.mem_Icc,mem_Icc,← tick_zero n,← tick_one n,
    (tick_strict n).le_iff_le,(tick_strict n).le_iff_le]

def Wins (H : ℝ → ℝ) (n : ℕ) (i : ℤ) : Prop :=
  (∀ j : ℤ, H (tick n j) ≤ H (tick n i)) ∧ ∀ j : ℤ, j < i → H (tick n j) < H (tick n i)

theorem Wins.unique (h : Wins H n i) (g : Wins H n j) : i = j :=
  le_antisymm (le_of_not_gt fun hj => (h.2 _ hj).not_ge (g.1 _))
    (le_of_not_gt fun hi => (g.2 _ hi).not_ge (h.1 _))

theorem Wins.bound (h : Wins H n i) (hh : ∀ t, R < |t| → H t < H 0) :
    |tick n i| ≤ R := by
  have hz := h.1 0
  rw [tick_zero] at hz
  exact le_of_not_gt fun h' => (hh _ h').not_ge hz

theorem winner (hR : 0 ≤ R) (hh : ∀ t, R < |t| → H t < H 0) (n : ℕ) :
    ∃ i, Wins H n i := by
  let S := Finset.Icc ⌈-R * ((n:ℝ)+1)⌉ ⌊R * ((n:ℝ)+1)⌋
  have hs (i : ℤ) : i ∈ S ↔ |tick n i| ≤ R := by
    have hp : 0 < (n:ℝ)+1 := by positivity
    rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,abs_le,tick,le_div_iff₀ hp,div_le_iff₀ hp]
  have hz : (0:ℤ) ∈ S := (hs 0).mpr (by simpa [tick_zero] using hR)
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun i => H (tick n i)) ⟨_,hz⟩
  let U := S.filter fun i => H (tick n i) = H (tick n m)
  obtain ⟨i,hi,hfirst⟩ := U.exists_min_image id ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  have he := (Finset.mem_filter.mp hi).2
  have h₀ := hmax 0 hz
  rw [tick_zero] at h₀
  have hout (j : ℤ) (hj : j ∉ S) : H (tick n j) < H (tick n i) :=
    (hh _ (lt_of_not_ge (mt (hs j).mpr hj))).trans_le (h₀.trans_eq he.symm)
  have hall (j : ℤ) : H (tick n j) ≤ H (tick n i) := by
    by_cases hj : j ∈ S
    · exact (hmax j hj).trans_eq he.symm
    exact (hout _ hj).le
  refine ⟨i,hall,fun j hj => ?_⟩
  by_cases h : j ∈ S
  · exact lt_of_le_of_ne (hall j) (fun e => hj.not_ge
      (hfirst j (Finset.mem_filter.mpr ⟨h,e.trans he⟩)))
  exact hout j h

end Contest
end DiskDet.DiameterGreen.Grid
