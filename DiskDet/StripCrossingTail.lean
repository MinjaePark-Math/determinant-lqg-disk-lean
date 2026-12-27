import DiskDet.StripCrossingChance

/-! The full infinite-time crossing law for Brownian motion of variance two and negative drift. -/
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

def above (d x : ℝ) : Set Motion := {f | ∃ t : ℝ, 0 ≤ t ∧ x < walk d f t}

theorem hit_sub (d x : ℝ) (n : ℕ) : hit d x n ⊆ above d x := by
  rintro g ⟨k,hk⟩
  exact ⟨_,time_nn n k,hk⟩

theorem hit_later (hf : f ∈ above d x) : ∀ᶠ n in atTop, f ∈ hit d x n := by
  obtain ⟨t,ht,hh⟩ := hf
  have h := ((walk_cont d f).continuousAt.tendsto.comp (tick_floor t)).eventually
    (lt_mem_nhds hh)
  filter_upwards [h] with n hn
  have he : 0 ≤ ⌊t * ((n:ℝ)+1)⌋ := Int.floor_nonneg.mpr (by positivity)
  refine ⟨⌊t * ((n:ℝ)+1)⌋.toNat,?_⟩
  have hs : time n ⌊t * ((n:ℝ)+1)⌋.toNat = tick n ⌊t * ((n:ℝ)+1)⌋ := by
    rw [time,tick,← Int.cast_natCast,Int.toNat_of_nonneg he]
  rw [hs]
  exact hn

theorem above_meas (d x : ℝ) : MeasurableSet (above d x) := by
  have he : above d x = ⋃ n, hit d x n := by
    refine Set.Subset.antisymm ?_ (iUnion_subset (hit_sub _ _))
    intro g hg
    exact mem_iUnion.mpr (hit_later hg).exists
  rw [he]
  exact MeasurableSet.iUnion (hit_meas _ _)

theorem above_law (hd : 0 < d) (hx : 0 ≤ x) :
    freeSource.map (path A) (above (-d) x) = ENNReal.ofReal (exp (-d*x)) := by
  apply tendsto_nhds_unique _ (chance_limit A hd (fun _ => hx) tendsto_const_nhds)
  unfold chance
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (above_meas _ _)
    (hit_meas _ _)
  apply Eventually.of_forall
  intro g
  by_cases hg : g ∈ above (-d) x
  · filter_upwards [hit_later hg] with n hn
    exact iff_of_true hn hg
  exact Eventually.of_forall fun n => iff_of_false (fun h => hg (hit_sub _ _ n h)) hg

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
