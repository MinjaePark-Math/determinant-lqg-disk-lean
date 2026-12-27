import DiskDet.StripMomentTests

/-! One-dimensional quadratic transfer under the driftless half-path law. -/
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

def linear (c b t : ℝ) := (√(scale c t))⁻¹ * exp (b^2*t/(4*scale c t))

theorem linear_pos (hc : 0 ≤ c) (ht : 0 < t) (b : ℝ) : 0 < linear c b t :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (scale_pos hc ht.le))) (exp_pos _)

theorem scalar_kernel (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    (∫⁻ g, weight c b (x+g t) ∂process A 2) = ENNReal.ofReal (linear c b t) *
      weight (c/scale c t) (b/scale c t) x := by
  have hm : Measurable (fun y => weight c b (x+y)) :=
    (weight_meas _ _).comp (measurable_const.add measurable_id)
  rw [← lintegral_map hm (continuous_eval_const t).measurable,Mirror.white A ht.le]
  change (∫⁻ y, weight c b (x+y) ∂gaussianReal 0 (varianceAt t)) = _
  rw [gaussian_add hc ht,mass_split hc ht,weight,← ENNReal.ofReal_mul (linear_pos hc ht _).le]
  rfl

theorem scalar_empty (p : ℝ → ℝ) (hc : 0 ≤ c) (ht : 0 < t) (b : ℝ) :
    scalar A ∅ p c b t = ENNReal.ofReal (linear c b t) := by
  have h := scalar_kernel A hc ht b 0
  simpa [scalar,earlier,weight,quad] using h

theorem prefactor_linear (c b t : ℝ) :
    linear c b t * linear c 0 t ^ 2 = prefactor c b t := by
  simp [prefactor,linear]
  ring

end Moments

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
