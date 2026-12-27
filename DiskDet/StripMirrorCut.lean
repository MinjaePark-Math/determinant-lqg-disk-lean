import DiskDet.StripMirrorEndpoint

/-! Reflecting the endpoint at the first crossing on a grid. -/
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

namespace Mirror
variable {F : ℝ → ℝ≥0∞} {s : ℝ}

theorem reflect (hs : 0 ≤ s) (hst : s ≤ t) {D : Set Motion} (hd : MeasurableSet D)
    (hF : Measurable F) :
    (∫⁻ f in history s ⁻¹' D, F (f t) ∂process A 2) =
    ∫⁻ f in history s ⁻¹' D, F (2*f s - f t) ∂process A 2 := by
  have hp : Measurable (fun z : Motion × Motion => z.1 s) :=
    (continuous_eval_const _).measurable.comp measurable_fst
  have hg : Measurable (fun z : Motion × Motion => z.2 (t-s)) :=
    (continuous_eval_const _).measurable.comp measurable_snd
  have h₁ := take_cut A hs hd (J := fun z => F (z.1 s + z.2 (t-s))) (hF.comp (hp.add hg))
  have h₂ := take_cut A hs hd (J := fun z => F (z.1 s + -z.2 (t-s))) (hF.comp (hp.add hg.neg))
  have hleft (f) : history s f s + restart s f (t-s) = f t := by
    rw [hist_eval hs,split_eval hst]
    ring
  have hright (f) : history s f s + -restart s f (t-s) = 2*f s - f t := by
    rw [hist_eval hs,split_eval hst]
    ring
  simp only [splitAt,hleft,hright] at h₁ h₂
  exact h₁.trans ((lintegral_congr fun p : Motion => flip A (sub_nonneg.mpr hst) hF (p s)).trans h₂.symm)

theorem first_history (x : ℝ) (n k : ℕ) :
    history (time n k) ⁻¹' first 0 x n k = first 0 x n k := by
  ext g
  have he (l : ℕ) (hl : l ≤ k) : walk 0 (history (time n k) g) (time n l) =
      walk 0 g (time n l) := by
    simp only [walk,history,ContinuousMap.coe_mk,abs_of_nonneg (time_nn n l),
      min_eq_left ((time_mono n).monotone hl)]
  simp only [mem_preimage,first,mem_setOf_eq,he k le_rfl]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by rw [he l hl.le]

theorem first_reflect (x : ℝ) (hst : time n k ≤ t) (hF : Measurable F) :
    (∫⁻ f in first 0 x n k, F (f t) ∂process A 2) =
      ∫⁻ f in first 0 x n k, F (2*f (time n k) - f t) ∂process A 2 := by
  have h := reflect A (time_nn n k) hst (first_meas 0 x n k) hF
  rwa [first_history] at h

end Mirror

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
