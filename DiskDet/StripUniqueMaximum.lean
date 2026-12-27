import DiskDet.StripTie

/-! A tied global maximum would give uncountably many disjoint events of positive probability. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.DiameterGreen.Grid
open Sobolev Semicircle TripleAction.Strip.Radius TripleAction.Strip.Radius.Fixed
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000
variable (A : SmoothBasis)

theorem tie_null (a : ℝ) {p q : ℝ} (h : p < q) (n : ℕ) :
    freeSource (path A ⁻¹' tie a p q n) = 0 := by
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := freeSource)
    (fun u => (moved_meas A p q u) (tie_meas a p q n)) (ties_disjoint A a h n)
  by_contra hn
  apply Set.not_countable_univ (α := ℝ)
  apply hc.mono
  intro u _
  rw [mem_setOf_eq,lt_iff_le_not_ge]
  refine ⟨zero_le _,fun hle => ?_⟩
  have hz := le_antisymm hle (zero_le _)
  have he := noise_ac (radial A q - radial A p) u hz
  rw [← Measure.map_apply (moved_meas A p q u) (tie_meas a p q n),moved_law,
    Measure.map_apply (path_meas A) (tie_meas a p q n)] at he
  exact hn he

theorem no_tie (a : ℝ) :
    ∀ᵐ ω ∂freeSource, ∀ s t, topAt a (path A ω) s → topAt a (path A ω) t → s = t := by
  have he : ∀ᵐ ω ∂freeSource, ∀ p q : ℚ, (p:ℝ) < q → ∀ n, path A ω ∉ tie a p q n :=
    ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr fun hp =>
      ae_all_iff.mpr fun n => by
        rw [ae_iff]
        exact measure_mono_null (fun _ h => not_not.mp h) (tie_null A a hp n)
  filter_upwards [he] with ω h
  have hn (s t : ℝ) (hst : s < t) (hs : topAt a (path A ω) s)
      (ht : topAt a (path A ω) t) : False := by
    obtain ⟨p,hsp,hpt⟩ := exists_rat_btwn hst
    obtain ⟨q,hpq,hqt⟩ := exists_rat_btwn hpt
    obtain ⟨n,h₁,h₂⟩ := (show ∃ n : ℕ, -s < n ∧ t < n from by
      obtain ⟨n,hN⟩ := exists_nat_gt (max (-s) t)
      exact ⟨n,max_lt_iff.mp hN⟩)
    exact h p q hpq n ⟨⟨s,⟨by linarith,hsp.le⟩,hs⟩,⟨t,⟨hqt.le,h₂.le⟩,ht⟩⟩
  intro s t hs ht
  exact le_antisymm (le_of_not_gt fun h => hn t s h ht hs) (le_of_not_gt fun h => hn s t h hs ht)

theorem unique_maximum {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∃! s, topAt a (path A ω) s := by
  filter_upwards [maximum_exists A ha,no_tie A a] with ω h hu
  obtain ⟨s,_,hs⟩ := h
  exact ⟨s,hs,fun t ht => hu t s ht hs⟩

end DiskDet.DiameterGreen.Grid
