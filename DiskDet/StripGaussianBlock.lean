import DiskDet.StripGaussianSquare

/-! The transformation of exponential quadratic tests of the three-dimensional Gaussian increment. -/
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

def block (c b : ℝ) (x : Point) :=
  weight c b x.1 * (weight c 0 x.2.1 * weight c 0 x.2.2)

theorem block_eq (c b : ℝ) (x : Point) :
    block c b x = ENNReal.ofReal (exp (-c * (size x)^2 + b*x.1/2)) := by
  unfold block weight quad size
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add,Real.sq_sqrt (by positivity)]
  congr 2
  ring

theorem block_meas (c b : ℝ) : Measurable (block c b) :=
  ((weight_meas c b).comp measurable_fst).mul
    (((weight_meas c 0).comp measurable_snd.fst).mul ((weight_meas c 0).comp measurable_snd.snd))

def prefactor (c b t : ℝ) := (√(scale c t))⁻¹ ^ 3 * exp (b^2*t/(4*scale c t))

theorem block_mass (hc : 0 ≤ c) (ht : 0 < t) (b : ℝ) (x : Point) :
    mass c b t x.1 * (mass c 0 t x.2.1 * mass c 0 t x.2.2) =
    prefactor c b t * exp (-(c/scale c t) * (size x)^2 + (b/scale c t)*x.1/2) := by
  unfold mass prefactor quad size
  rw [Real.sq_sqrt (by positivity)]
  have he (a A B C : ℝ) :
      a*exp A * (a*exp B * (a*exp C)) = a^3 * exp (A+B+C) := by rw [exp_add,exp_add]; ring
  rw [he,mul_assoc _ (exp _),← exp_add]
  have hs := scale_pos hc ht.le
  congr 2
  field_simp
  ring

theorem block_step (hc : 0 ≤ c) (ht : 0 < t) (b : ℝ) (x : Point) :
    (∫⁻ z, block c b (x+z) ∂law 0 (varianceAt t)) =
    ENNReal.ofReal (prefactor c b t) * block (c/scale c t) (b/scale c t) x := by
  have hw (p r : ℝ) : Measurable (fun y => weight c p (r+y)) :=
    (weight_meas c p).comp (measurable_const.add measurable_id)
  have hz : Measurable (fun z : ℝ × ℝ => weight c 0 (x.2.1+z.1) * weight c 0 (x.2.2+z.2)) :=
    ((hw _ _).comp measurable_fst).mul ((hw _ _).comp measurable_snd)
  change (∫⁻ z, weight c b (x.1+z.1) *
    (weight c 0 (x.2.1+z.2.1) * weight c 0 (x.2.2+z.2.2))
    ∂TripleAction.Strip.Radius.law 0 (varianceAt t)) = _
  unfold TripleAction.Strip.Radius.law
  rw [lintegral_prod_mul (hw b x.1).aemeasurable hz.aemeasurable,
    lintegral_prod_mul (hw 0 x.2.1).aemeasurable (hw 0 x.2.2).aemeasurable,
    gaussian_add hc ht,gaussian_add hc ht,gaussian_add hc ht,block_eq,
    ← ENNReal.ofReal_mul (mass_pos hc ht.le _ _).le,
    ← ENNReal.ofReal_mul (mass_pos hc ht.le _ _).le,block_mass hc ht,
    ENNReal.ofReal_mul]
  unfold prefactor
  positivity

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
