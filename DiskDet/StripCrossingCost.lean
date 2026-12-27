import DiskDet.StripFirstPassage

/-! The first grid crossing with negative drift is an exponentially weighted crossing with positive drift. -/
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

def fee (d x : ℝ) (n k : ℕ) (f : Motion) :=
  (first d x n k).indicator (fun g => ENNReal.ofReal (exp (-d * walk d g (time n k)))) f

theorem fee_meas (d x : ℝ) (n k : ℕ) : Measurable (fee d x n k) :=
  (measurable_const.mul (walk_meas _ _)).exp.ennreal_ofReal.indicator (first_meas _ _ _ _)

theorem first_cost (d x : ℝ) (n k : ℕ) :
    freeSource.map (path A) (first (-d) x n k) =
      ∫⁻ ω, fee d x n k (path A ω) ∂freeSource := by
  let b := time n k
  let J := (first (-d) x n k).indicator (fun _ => (1 : ℝ≥0∞))
  have hj : Measurable J := measurable_const.indicator (first_meas _ _ _ _)
  have hd : Measurable (HalfPlane.tilt (-d) (2*|b|) ∘ radial A b) :=
    ((measurable_const.mul (radial_meas A b)).sub measurable_const).exp.ennreal_ofReal
  have hu : Measurable (fun ω => J (moved A 0 b (-d) ω)) := hj.comp (moved_meas A 0 b (-d))
  rw [← setLIntegral_one,← lintegral_indicator (first_meas _ _ _ _),
    ← moved_law A 0 b (-d),lintegral_map hj (moved_meas A 0 b (-d)),
    changeNoise,increment_variance,sub_zero,show radial A 0 = 0 from sub_self _,sub_zero,
    lintegral_withDensity_eq_lintegral_mul _ hd hu]
  apply lintegral_congr_ae
  filter_upwards [modification A b] with ω h
  change path A ω b = _ at h
  have he : HalfPlane.tilt (-d) (2*|b|) (radial A b ω) =
      ENNReal.ofReal (exp (-d * walk d (path A ω) b)) := by
    rw [walk,h,HalfPlane.tilt,abs_of_nonneg (time_nn n k)]
    congr 2
    ring
  have hi := shifted_first A (-d) x n k ω
  rw [neg_neg] at hi
  change HalfPlane.tilt (-d) (2*|b|) (radial A b ω) * J _ = _
  rw [he]
  simp only [fee,J,Set.indicator,b,mul_ite,mul_one,mul_zero]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (hi.mp h₁)).elim
  · exact (h₁ (hi.mpr h₂)).elim
  · rfl

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
