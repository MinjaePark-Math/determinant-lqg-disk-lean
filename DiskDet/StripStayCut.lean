import DiskDet.StripConditionalFuture

/-! Survival to infinite time equals survival up to a cut followed by a fresh survival test. -/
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

def passes (x t : ℝ) : Set (Motion × Motion) :=
  {z | z.1 ∈ stay x ∧ z.2 ∈ stay (x - z.1 t)}

theorem passes_meas (x t : ℝ) : MeasurableSet (passes x t) := by
  have hc : IsClosed (passes x t) := by
    change IsClosed ((Prod.fst ⁻¹' stay x) ∩
      {z : Motion × Motion | ∀ s : ℝ, 0 ≤ s → z.2 s ≤ x - z.1 t})
    apply ((stay_closed x).preimage continuous_fst).inter
    simp only [setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((continuous_eval_const _).comp continuous_snd)
        (continuous_const.sub ((continuous_eval_const _).comp continuous_fst))
  exact hc.measurableSet

theorem passes_eq (x : ℝ) (ht : 0 ≤ t) : splitAt t ⁻¹' passes x t = stay x := by
  ext g
  change (history t g ∈ stay x ∧ restart t g ∈ stay (x - history t g t)) ↔ g ∈ stay x
  rw [hist_eval ht]
  have he (s : ℝ) (hs : 0 ≤ s) : restart t g s = g (s+t) - g t := by
    simp [restart,plus,recut,abs_of_nonneg hs]
  constructor
  · rintro ⟨h,k⟩ s hs
    rcases le_total s t with hst|hst
    · simpa only [history,ContinuousMap.coe_mk,abs_of_nonneg hs,min_eq_left hst] using h s hs
    have hk := k _ (sub_nonneg.mpr hst)
    rwa [he _ (sub_nonneg.mpr hst),sub_add_cancel,sub_le_sub_iff_right] at hk
  intro h
  constructor
  · intro s _
    exact h (min |s| t) (le_min (abs_nonneg _) ht)
  intro s hs
  rw [he s hs]
  exact (sub_le_sub_iff_right _).mpr (h _ (add_nonneg hs ht))

theorem split_stay (a x : ℝ) (ht : 0 ≤ t) :
    ((process A a).restrict (stay x)).map (splitAt t) =
      (((process A a).map (history t)).prod (process A a)).restrict (passes x t) := by
  rw [← split_product A a ht,Measure.restrict_map (split_meas t) (passes_meas _ _),passes_eq x ht]

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
