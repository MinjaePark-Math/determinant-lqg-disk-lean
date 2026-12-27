import DiskDet.StripKilledTransition

/-! Completing the square in a heat kernel with quadratic and linear weights. -/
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

def scale (c t : ℝ) := 1 + 4*c*t

theorem scale_ge (hc : 0 ≤ c) (ht : 0 ≤ t) : 1 ≤ scale c t :=
  le_add_of_nonneg_right (by positivity)

theorem scale_pos (hc : 0 ≤ c) (ht : 0 ≤ t) : 0 < scale c t :=
  lt_of_lt_of_le one_pos (scale_ge hc ht)

def varianceAt (t : ℝ) : ℝ≥0 := 2 * |t|.toNNReal

theorem variance_coe (ht : 0 ≤ t) : (varianceAt t : ℝ) = 2*t := by
  simp [varianceAt,abs_of_nonneg ht,Real.coe_toNNReal _ ht]

theorem variance_pos (ht : 0 < t) : 0 < varianceAt t :=
  mul_pos (by norm_num) (Real.toNNReal_pos.mpr (abs_pos.mpr ht.ne'))

def quad (c b y : ℝ) := -c*y^2 + b*y/2

def mass (c b t x : ℝ) :=
  (√(scale c t))⁻¹ * exp ((quad c b x + b^2*t/4) / scale c t)

theorem mass_pos (hc : 0 ≤ c) (ht : 0 ≤ t) (b x : ℝ) : 0 < mass c b t x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (scale_pos hc ht))) (exp_pos _)

theorem complete (hc : 0 ≤ c) (ht : 0 < t) (b x y : ℝ) :
    -(y-x)^2 / (2*(2*t)) + quad c b y =
      (quad c b x + b^2*t/4) / scale c t +
      -(y - (x+b*t)/scale c t)^2 / (2*(2*t/scale c t)) := by
  have hs := scale_pos hc ht.le
  field_simp
  unfold scale quad
  ring

theorem density (hc : 0 ≤ c) (ht : 0 < t) (b x y : ℝ) :
    gaussianPDFReal x (varianceAt t) y * exp (quad c b y) =
      mass c b t x * gaussianPDFReal ((x+b*t)/scale c t) (varianceAt (t/scale c t)) y := by
  have hs := scale_pos hc ht.le
  have hv := div_pos ht hs
  rw [gaussianPDFReal_def,gaussianPDFReal_def,variance_coe ht.le,variance_coe hv.le,
    mul_assoc,← exp_add,complete hc ht b x y,mass,exp_add]
  have he : 2 * π * (2 * (t / scale c t)) = 2 * π * (2 * t) / scale c t := by ring
  rw [he,Real.sqrt_div (by positivity),← mul_div_assoc]
  field_simp

def weight (c b y : ℝ) := ENNReal.ofReal (exp (quad c b y))

theorem weight_meas (c b : ℝ) : Measurable (weight c b) := by
  unfold weight quad
  fun_prop

theorem gaussian_integral (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    (∫⁻ y, weight c b y ∂gaussianReal x (varianceAt t)) =
      ENNReal.ofReal (mass c b t x) := by
  have hs := scale_pos hc ht.le
  have hv := (variance_pos (div_pos ht hs)).ne'
  let m := (x+b*t)/scale c t
  rw [gaussianReal_of_var_ne_zero _ (variance_pos ht).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (weight_meas c b)]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (mass c b t x) * gaussianPDF m (varianceAt (t/scale c t)) y := by
      apply lintegral_congr
      intro y
      change gaussianPDF x (varianceAt t) y * weight c b y = _
      rw [gaussianPDF,weight,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (mass_pos hc ht.le _ _).le,density hc ht]
    _ = _ := by rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ hv,mul_one]

theorem gaussian_add (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    (∫⁻ y, weight c b (x+y) ∂gaussianReal 0 (varianceAt t)) =
      ENNReal.ofReal (mass c b t x) := by
  rw [← lintegral_map (weight_meas c b) (show Measurable (fun y : ℝ => x + y) from measurable_const.add measurable_id),
    gaussianReal_map_const_add,zero_add,gaussian_integral hc ht]

theorem gaussian_sub (hc : 0 ≤ c) (ht : 0 < t) (b x : ℝ) :
    (∫⁻ y, weight c b (x-y) ∂gaussianReal 0 (varianceAt t)) =
      ENNReal.ofReal (mass c b t x) := by
  rw [← lintegral_map (weight_meas c b) (show Measurable (fun y : ℝ => x - y) from measurable_const.sub measurable_id),
    gaussianReal_map_const_sub,sub_zero,gaussian_integral hc ht]

end Transfer

end Crossing

end Contest
end DiskDet.DiameterGreen.Grid
