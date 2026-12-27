import DiskDet.StripCrossingLimit

/-! The limiting probability of hitting a barrier and the bound on every mesh. -/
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

def chance (d x : ℝ) (n : ℕ) := freeSource.map (path A) (hit (-d) x n)

theorem chance_le (hd : 0 < d) (x : ℝ) (n : ℕ) :
    chance A d x n ≤ ENNReal.ofReal (exp (-d*x)) := by
  rw [chance,hit_cost]
  exact (lintegral_mono (fun ω => cost_le hd x n (path A ω))).trans_eq (by simp)

theorem chance_along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hd : 0 < d) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => chance A d (u n) (φ n)) atTop (𝓝 (ENNReal.ofReal (exp (-d*x)))) := by
  simp only [chance,hit_cost]
  let F := fun n ω => cost d (u n) (φ n) (path A ω)
  have hF (n) : Measurable (F n) := (cost_meas _ _ _).comp (path_meas A)
  have hb (n) : F n ≤ᶠ[ae freeSource] (fun _ => (1 : ℝ≥0∞)) := by
    apply Eventually.of_forall
    intro ω
    refine (cost_le hd _ _ _).trans ?_
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (hu n)))
  have hl : ∀ᵐ ω ∂freeSource, Tendsto (fun n => F n ω) atTop (𝓝 (ENNReal.ofReal (exp (-d*x)))) := by
    filter_upwards [high A hd x,path_zero A] with ω hh hz
    obtain ⟨m,hm⟩ := hh
    exact fee_along hφ hu ht hz m hm
  simpa using tendsto_lintegral_of_dominated_convergence
    (f := fun _ => ENNReal.ofReal (exp (-d*x))) _ hF hb (by simp) hl

theorem chance_limit (hd : 0 < d) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (ht : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => chance A d (u n) n) atTop (𝓝 (ENNReal.ofReal (exp (-d*x)))) :=
  chance_along A tendsto_id hd hu ht

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
