import DiskDet.StripProbeIntegral

/-! The normalized transform of the surviving gap evolves by the three-dimensional Gaussian coefficient. -/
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

def step (d c b t : ℝ) := exp (-d^2*t/4) * prefactor c b t

def normalized (d c b x : ℝ) := d/b * ratio d c b x

theorem kernel_gap (d x : ℝ) : kernel d x = exp (-d*x/2) * wave d x := by
  have he := wave_factor d x 0 0
  simpa [front] using he

theorem mass_split (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    mass c b t x = (√(scale c t))⁻¹ * exp (b^2*t/(4*scale c t)) *
      exp (quad (c/scale c t) (b/scale c t) x) := by
  rw [mass,mul_assoc,← exp_add]
  have hs := scale_pos hc ht.le
  congr 2
  unfold quad
  field_simp
  ring

theorem mass_diff (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    mass c b t x - mass c (-b) t x =
      (√(scale c t))⁻¹ * exp (b^2*t/(4*scale c t)) *
      (exp (-(c/scale c t)*x^2) * wave (b/scale c t) x) := by
  rw [mass_split hc ht,mass_split hc ht,neg_sq,neg_div,← mul_sub,quad_diff]

theorem probe_step (ha : a ∈ Ioo (0:ℝ) 2) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : 0 < t) (hx : 0 < x) :
    drift a / b * ((raw A a c b t x).toReal / kernel (drift a) x) =
      step (drift a) c b t * normalized (drift a) (c/scale c t) (b/scale c t) x := by
  have hs := scale_pos hc ht.le
  have hw := wave_pos (drift_pos ha) hx
  rw [raw_eq A ha hb hc ht hx.le,mass_diff hc ht,kernel_gap,front,sub_eq_add_neg,
    exp_add,step,normalized,ratio,prefactor]
  rw [show -(drift a ^ 2 * t / 4) = -(drift a ^ 2) * t / 4 by ring]
  have hr : 0 < √(scale c t) := Real.sqrt_pos.mpr hs
  field_simp
  rw [Real.sq_sqrt hs.le]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
