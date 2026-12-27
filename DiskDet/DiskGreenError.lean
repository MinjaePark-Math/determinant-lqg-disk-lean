import DiskDet.FaultSplitMass
import Mathlib.Analysis.Complex.Isometry

/-! ## FaultSplitTrace -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

theorem weighted_split (ha : 0 < a) (hs : 0 < s) (q w : ℂ → ℝ) (y x : ℂ) :
    q y * w y ^ 2 * imageSymbol w a s y x =
      (weightedFault q w (innerFault w s (fuse a s)) y x +
        weightedFault q w (wallFault w s (fuse a s)) y x) -
        weightedFault q w (crossFault w a s) y x := by
  rw [symbols_split ha hs]
  unfold weightedFault
  ring

include hq hσ in
theorem correction_split (ht : s ∈ Ioo 0 t) :
    correctionIntegrand σ q t s = fluxScale (t-s) s * (
      pairMass (weightedFault q (metricRoot σ) (innerFault (metricRoot σ) s (fuse (t-s) s))) +
      pairMass (weightedFault q (metricRoot σ) (wallFault (metricRoot σ) s (fuse (t-s) s))) -
      pairMass (weightedFault q (metricRoot σ) (crossFault (metricRoot σ) (t-s) s))) := by
  have ha := sub_pos.mpr ht.2
  have h := metricRoot_smooth hσ
  have hi := weighted_pair_cont hq h (inner_pair_cont h s (fuse (t-s) s))
  have he := weighted_pair_cont hq h (wall_pair_cont h s (fuse (t-s) s))
  have hc := weighted_pair_cont hq h (cross_pair_cont h (t-s) s)
  have hj : Continuous (Function.uncurry (fun y x =>
      weightedFault q (metricRoot σ) (innerFault (metricRoot σ) s (fuse (t-s) s)) y x +
      weightedFault q (metricRoot σ) (wallFault (metricRoot σ) s (fuse (t-s) s)) y x)) :=
    hi.add he
  rw [← pairMass_add hi he,← pairMass_sub hj hc,← pairMass_mul]
  unfold correctionIntegrand kernelPair pairMass
  simp_rw [image_symbol hσ ha ht.1,weighted_split ha ht.1]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentRotate -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

variable {v : ℂ}

def quadraticTilt (w : ℂ → ℝ) (x v : ℂ) :=
  w x * fderiv ℝ (fderiv ℝ w) x v v / 2 - (fderiv ℝ w x v)^2

theorem complex_split (v : ℂ) : v = v.re • (1:ℂ) + v.im • Complex.I := by
  apply Complex.ext <;> simp

theorem rotate_linear (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v ^ 2 + L (Complex.I*v) ^ 2 = ‖v‖^2 * (L 1 ^ 2 + L Complex.I ^ 2) := by
  conv_lhs => rw [complex_split v]
  simp only [mul_add,mul_smul_comm,mul_one,Complex.I_mul_I,map_add,map_smul,map_neg,
    smul_eq_mul]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem rotate_bilinear (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v v + L (Complex.I*v) (Complex.I*v) =
      ‖v‖^2 * (L 1 1 + L Complex.I Complex.I) := by
  conv_lhs => rw [complex_split v]
  simp only [mul_add,mul_smul_comm,mul_one,Complex.I_mul_I,map_add,map_smul,map_neg,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    smul_eq_mul]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem tilt_rotate (w : ℂ → ℝ) (x v : ℂ) :
    quadraticTilt w x v + quadraticTilt w x (Complex.I*v) =
      ‖v‖^2 * (w x * (Δ w) x / 2 - gradientSq w x) := by
  simp only [quadraticTilt,laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,gradientSq,direction]
  linear_combination w x / 2 * rotate_bilinear (fderiv ℝ (fderiv ℝ w) x) v -
    rotate_linear (fderiv ℝ w x) v

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentSymbol -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

def quadraticSymbol (w : ℂ → ℝ) (s : ℝ) (x v : ℂ) :=
  quadraticTilt w x v * speedRatio (w x ^ 2) s (‖v‖^2) +
    w x * ‖v‖^2 * (Δ w) x / 4 -
    (w x * ‖v‖^2)^2 * gradientSq w x / (16*s)

theorem metric_gradient (x : ℂ) (h : ContDiff ℝ ∞ σ) :
    gradientSq (metricRoot σ) x = metricRoot σ x ^ 2 * gradientSq σ x := by
  unfold gradientSq metricRoot
  rw [disk_exponential h,disk_exponential h]
  ring

theorem metric_lap (x : ℂ) (h : ContDiff ℝ ∞ σ) :
    (Δ (metricRoot σ)) x = metricRoot σ x * ((Δ σ) x + gradientSq σ x) := by
  simpa [metricRoot] using disk_exp_lap h 1 x

theorem quadratic_rotate (w : ℂ → ℝ) (s : ℝ) (x v : ℂ) :
    quadraticSymbol w s x v + quadraticSymbol w s x (Complex.I*v) =
      ‖v‖^2/2 * (2 - w x^2*‖v‖^2/(4*s)) * (w x*(Δ w) x - gradientSq w x) := by
  rw [quadraticSymbol,quadraticSymbol,norm_mul,Complex.norm_I,one_mul,speedRatio]
  linear_combination (1 - w x^2*‖v‖^2/(4*s))*tilt_rotate w x v

include hσ in
theorem metric_rotate (s : ℝ) (x v : ℂ) :
    quadraticSymbol (metricRoot σ) s x v + quadraticSymbol (metricRoot σ) s x (Complex.I*v) =
      ‖v‖^2/2 * (2 - metricRoot σ x^2*‖v‖^2/(4*s)) * metricRoot σ x^2 * (Δ σ) x := by
  rw [quadratic_rotate,metric_gradient x hσ,metric_lap x hσ]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentQuartic -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}
theorem radial_fifth (hk : 0 < k) :
    (∫ r in Ioi (0:ℝ), r^5 * fluxGaussian k (r^2)) = 64*k^3 := by
  have e := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 5)
    (b := 1/(4*k)) (by norm_num) (by norm_num) (by positivity)
  rw [show (-(5+1)/2 : ℝ) = -(3:ℝ) by norm_num, Real.rpow_neg (by positivity),
    show ((5+1)/2 : ℝ) = 3 by norm_num,show Real.Gamma 3 = 2 by
      norm_num] at e
  norm_num [Real.rpow_ofNat] at e
  unfold fluxGaussian
  norm_num [Real.rpow_ofNat]
  rw [e]
  field_simp
  ring

theorem plane_quartic (hk : 0 < k) :
    (∫ z : ℂ, ‖z‖^4 * fluxGaussian k (‖z‖^2)) = 128*π*k^3 := by
  let f := fun r : ℝ => r^5 * fluxGaussian k (r^2)
  let g := fun _ : ℝ => (1:ℝ)
  rw [← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, f p.1 * g p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      simp only [Complex.norm_polarCoord_symm,abs_of_pos hpos,smul_eq_mul]
      unfold f g
      ring
    _ = _ := by
      rw [Measure.volume_eq_prod,setIntegral_prod_mul]
      unfold f g
      rw [radial_fifth hk,setIntegral_const,smul_eq_mul,mul_one,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentPlane -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

theorem quadratic_integrable (hk : 0 < k) :
    Integrable (fun z : ℂ => ‖z‖^2 * fluxGaussian k (‖z‖^2)) := by
  simpa using moment_integrable hk 0

theorem quartic_integrable (hk : 0 < k) :
    Integrable (fun z : ℂ => ‖z‖^4 * fluxGaussian k (‖z‖^2)) := by
  by_contra h
  have e := plane_quartic hk
  rw [integral_undef h] at e
  exact (show 0 < 128*π*k^3 by positivity).ne e

def quarterPlane : ℂ ≃ₗᵢ[ℝ] ℂ :=
  _root_.rotation ⟨Complex.I,by change dist Complex.I (0:ℂ) = 1; simp⟩

theorem quarter_integral (F : ℂ → ℝ) :
    (∫ z, F (Complex.I*z) ∂volume) = ∫ z, F z ∂volume :=
  quarterPlane.measurePreserving.integral_comp
    quarterPlane.toHomeomorph.measurableEmbedding F

theorem quarter_average {F : ℂ → ℝ} (hF : Integrable F) :
    (∫ z, F z) = ∫ z, (F z + F (Complex.I*z))/2 := by
  have h : Integrable (fun z => F (Complex.I*z)) :=
    quarterPlane.measurePreserving.integrable_comp_of_integrable hF
  rw [integral_div,integral_add hF h,quarter_integral]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentControl -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

theorem quadratic_tilt_bound (w : ℂ → ℝ) (x : ℂ) :
    ∃ C : ℝ, ∀ v : ℂ, ‖quadraticTilt w x v‖ ≤ C * ‖v‖^2 := by
  let L := fderiv ℝ (fderiv ℝ w) x
  let D := fderiv ℝ w x
  refine ⟨‖w x‖ * ‖L‖ / 2 + ‖D‖^2,fun v => ?_⟩
  have hl : ‖L v v‖ ≤ ‖L‖ * ‖v‖^2 := by
    refine ((L v).le_opNorm v).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg _)
  have he := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm v) 2
  rw [mul_pow] at he
  unfold quadraticTilt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),norm_pow]
  change ‖w x‖ * ‖L v v‖ / 2 + ‖D v‖^2 ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hl (norm_nonneg (w x))]

theorem tilt_plane_integrable (hk : 0 < k) (w : ℂ → ℝ) (x : ℂ) :
    Integrable (fun v => quadraticTilt w x v * fluxGaussian k (‖v‖^2)) ∧
    Integrable (fun v => quadraticTilt w x v * ‖v‖^2 * fluxGaussian k (‖v‖^2)) := by
  obtain ⟨C,hC⟩ := quadratic_tilt_bound w x
  constructor
  · apply ((quadratic_integrable hk).const_mul C).mono' (by
      apply Continuous.aestronglyMeasurable
      unfold quadraticTilt fluxGaussian
      fun_prop)
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (fluxGaussian_pos _ _).le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC v) (fluxGaussian_pos _ _).le
  apply ((quartic_integrable hk).const_mul C).mono' (by
    apply Continuous.aestronglyMeasurable
    unfold quadraticTilt fluxGaussian
    fun_prop)
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (fluxGaussian_pos _ _).le,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC v)
    (sq_nonneg _)) (fluxGaussian_pos _ _).le).trans_eq ?_
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentAverage -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

theorem quadratic_symbol_integrable (hk : 0 < k) (w : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    Integrable (fun v => quadraticSymbol w s x v * fluxGaussian k (‖v‖^2)) := by
  obtain ⟨ha,hb⟩ := tilt_plane_integrable hk w x
  have he := ((ha.sub (hb.const_mul (w x ^ 2/(4*s)))).add
    ((quadratic_integrable hk).const_mul (w x*(Δ w) x/4))).sub
    ((quartic_integrable hk).const_mul (w x^2*gradientSq w x/(16*s)))
  apply he.congr
  filter_upwards with v
  simp only [Pi.add_apply,Pi.sub_apply,quadraticSymbol,speedRatio]
  ring

def symbolAverage (σ : ℂ → ℝ) (s k : ℝ) (x v : ℂ) :=
  (metricRoot σ x ^ 2 * (Δ σ) x / 2) * (‖v‖^2 * fluxGaussian k (‖v‖^2)) -
  (metricRoot σ x ^ 4 * (Δ σ) x / (16*s)) * (‖v‖^4 * fluxGaussian k (‖v‖^2))

include hσ in
theorem symbol_average (hk : 0 < k) (x : ℂ) (s : ℝ) :
    (∫ v, quadraticSymbol (metricRoot σ) s x v * fluxGaussian k (‖v‖^2)) =
      ∫ v, symbolAverage σ s k x v := by
  rw [quarter_average (quadratic_symbol_integrable hk _ _ _)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [norm_mul,Complex.norm_I,one_mul,← add_mul,metric_rotate hσ,symbolAverage]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentDensity -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

theorem average_moment (hk : 0 < k) (σ : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    (∫ v, symbolAverage σ s k x v) =
      metricRoot σ x^2 * (Δ σ) x/2 * (16*π*k^2) -
      metricRoot σ x^4 * (Δ σ) x/(16*s) * (128*π*k^3) := by
  unfold symbolAverage
  rw [integral_sub ((quadratic_integrable hk).const_mul _) ((quartic_integrable hk).const_mul _),
    integral_const_mul,integral_const_mul,plane_quadratic hk,plane_quartic hk]

def quadraticDensity (σ q : ℂ → ℝ) (s k : ℝ) (x v : ℂ) :=
  (q x * metricRoot σ x ^ 2) *
    (quadraticSymbol (metricRoot σ) s x v * fluxGaussian (k / metricRoot σ x ^ 2) (‖v‖^2))

theorem quadratic_density_int (hk : 0 < k) (σ q : ℂ → ℝ) (x : ℂ) (s : ℝ) :
    Integrable (quadraticDensity σ q s k x) :=
  (quadratic_symbol_integrable (div_pos hk (pow_pos (metricRoot_pos σ x) 2)) _ _ _).const_mul _

include hσ in
theorem quadratic_density_mass (hk : 0 < k) (hs : 0 < s) (q : ℂ → ℝ) (x : ℂ) :
    (∫ v, quadraticDensity σ q s k x v) = 8*π*k^2*(1-k/s)*(q x * (Δ σ) x) := by
  have hw := metricRoot_pos σ x
  have hh := div_pos hk (pow_pos hw 2)
  unfold quadraticDensity
  rw [integral_const_mul,symbol_average hσ hh,average_moment hh]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InnerMomentScale -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) {b : ℝ}

def lapMass (σ q : ℂ → ℝ) := (∫ x in D, q x * (Δ σ) x)/(2*π)

def innerLeading (σ q : ℂ → ℝ) (t s : ℝ) :=
  fluxScale (t-s) s *
    (∫ x in D, ∫ y : ℂ, quadraticDensity σ q s (fuse (t-s) s) x (y-x))

include hσ
theorem inner_value (ht : s ∈ Ioo 0 t) (q : ℂ → ℝ) :
    innerLeading σ q t s = -bulkTime t s * lapMass σ q := by
  have ha := sub_pos.mpr ht.2
  have hs := ht.1
  have hp := hs.trans ht.2
  have he (x : ℂ) : (∫ y : ℂ, quadraticDensity σ q s (fuse (t-s) s) x (y-x)) =
      8*π*fuse (t-s) s ^ 2 * (1-fuse (t-s) s/s) * (q x * (Δ σ) x) := by
    simp_rw [show ∀ y : ℂ, y-x = -x+y by intro y;ring]
    rw [integral_add_left_eq_self (μ := volume)
      (quadraticDensity σ q s (fuse (t-s) s) x) (-x),
      quadratic_density_mass hσ (fuse_pos ha hs) hs]
  unfold innerLeading
  simp_rw [he]
  rw [integral_const_mul,bulkTime,lapMass,fluxScale,fuse,sub_add_cancel]
  field_simp
  ring

theorem inner_integral (ht : 0 < t) (q : ℂ → ℝ) :
    (∫ s in Ioo 0 t, innerLeading σ q t s) = lapMass σ q/6 := by
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
    (f := innerLeading σ q t) (g := fun s => -bulkTime t s * lapMass σ q)
    (fun _ hs => inner_value hσ hs q)
  rw [he,integral_mul_const,integral_neg,bulkTime_integral ht]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenPower -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

def diskPow (n : ℕ) (x : ℂ) := (‖x‖^2)^n

theorem diskPow_smooth (n : ℕ) : ContDiff ℝ ∞ (diskPow n) :=
  (ContDiff.norm_sq ℝ contDiff_id).pow n

theorem diskPow_nonneg (n : ℕ) (x : ℂ) : 0 ≤ diskPow n x :=
  pow_nonneg (sq_nonneg _) n

theorem diskPow_mass (n : ℕ) : (∫ x in D, diskPow n x) = π/((n:ℝ)+1) := by
  have h := slack_integral (g := fun u => (1-u)^n) (by fun_prop)
  simp only [slack,sub_sub_cancel] at h
  have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun x : ℝ => x^n) 1
  rw [← intervalIntegral.integral_of_le zero_le_one,he,sub_zero,sub_self,integral_pow] at h
  simpa [diskPow,div_eq_mul_inv] using h

theorem diskPow_surface (n : ℕ) (q : ℂ → ℝ) :
    (∫ x in D, diskPow n x * surfaceValue q x) = (π/((n:ℝ)+1))*boundaryMean q := by
  rw [← diskPow_mass]
  simpa only [slack,sub_sub_cancel,diskPow] using surface_integral q (fun u => (1-u)^n)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenRim -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

theorem diskPow_slack (n : ℕ) :
    (∫ x in D, diskPow n x * slack x) = π/((n:ℝ)+1) - π/((n:ℝ)+2) := by
  have he (x : ℂ) : diskPow n x * slack x = diskPow n x - diskPow (n+1) x := by
    rw [slack,diskPow,diskPow,pow_succ]
    ring
  simp_rw [he]
  rw [integral_sub (disk_int (diskPow_smooth n).continuous)
    (disk_int (diskPow_smooth (n+1)).continuous),diskPow_mass,diskPow_mass]
  push_cast
  ring

include hg in
theorem diskPow_surface_int (n : ℕ) :
    IntegrableOn (fun x => diskPow n x * surfaceValue g x) D := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  apply (disk_int ((diskPow_smooth n).continuous.mul (continuous_const (y := M)))).mono'
    (((diskPow_smooth n).continuous.measurable.mul (surface_meas hg)).aestronglyMeasurable)
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (diskPow_nonneg _ _)]
  apply mul_le_mul_of_nonneg_left _ (diskPow_nonneg _ _)
  apply hM
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenLimit -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

include hg
theorem diskPow_error :
    ∃ K : ℝ, ∀ n : ℕ, ‖((n:ℝ)+1) * (∫ x in D, diskPow n x * g x) - π * boundaryMean g‖ ≤
      K/((n:ℝ)+2) := by
  obtain ⟨K,hK,h⟩ := surface_deviation hg
  refine ⟨K*π,fun n => ?_⟩
  have hf := (diskPow_smooth n).continuous
  have hj := disk_int ((hf.mul slack_smooth.continuous).mul (continuous_const (y := K)))
  have e : π*boundaryMean g = ((n:ℝ)+1)*(∫ x in D, diskPow n x * surfaceValue g x) := by
    rw [diskPow_surface]
    field_simp
  rw [e,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
    ← integral_sub (disk_int (hf.mul hg.continuous)) (diskPow_surface_int hg n)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hj ?_)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (diskPow_nonneg _ _),mul_assoc,mul_comm _ K]
    exact mul_le_mul_of_nonneg_left (h _ hx) (diskPow_nonneg _ _)
  rw [integral_mul_const,diskPow_slack]
  field_simp
  ring

theorem diskPow_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * ∫ x in D, diskPow n x * g x) atTop
      (𝓝 (π*boundaryMean g)) := by
  obtain ⟨K,h⟩ := diskPow_error hg
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) h
      (tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+2 by linarith) tendsto_natCast_atTop_atTop)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenGradient -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

theorem diskPow_direction (n : ℕ) (v x : ℂ) :
    direction (diskPow (n+1)) v x = 2*((n:ℝ)+1)*diskPow n x*⟪x,v⟫_ℝ := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.pow (n+1)
  unfold direction diskPow
  erw [h.fderiv]
  simp
  ring

def normalProbe (g : ℂ → ℝ) (v x : ℂ) := ⟪x,v⟫_ℝ * g x

include hg
theorem normal_probe_smooth (v : ℂ) : ContDiff ℝ ∞ (normalProbe g v) :=
  (contDiff_id.inner ℝ contDiff_const).mul hg

theorem diskPow_product (n : ℕ) (v x : ℂ) :
    direction (fun z => (1-diskPow (n+1) z)*g z) v x =
      (1-diskPow (n+1) x)*direction g v x -
        2*((n:ℝ)+1)*(diskPow n x * normalProbe g v x) := by
  rw [disk_product (contDiff_const.sub (diskPow_smooth _)) hg]
  have he : direction (fun z => 1-diskPow (n+1) z) v x = -direction (diskPow (n+1)) v x := by
    unfold direction
    erw [((((diskPow_smooth (n+1)).differentiable (by simp) x).hasFDerivAt).const_sub (1:ℝ)).fderiv]
    simp
  simp only [he,diskPow_direction,normalProbe]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenTest -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

include hg
theorem diskPow_flux (v : ℂ) (n : ℕ) :
    (∫ x in D, (1-diskPow (n+1) x)*direction g v x) =
      2 * (((n:ℝ)+1) * ∫ x in D, diskPow n x * normalProbe g v x) := by
  have h := disk_flux (g := fun z => (1-diskPow (n+1) z)*g z) ((contDiff_const.sub (diskPow_smooth (n+1))).mul hg)
    (fun x hx => by simp [diskPow,hx]) v
  change (∫ x in D, direction (fun z => (1-diskPow (n+1) z)*g z) v x) = 0 at h
  simp_rw [diskPow_product hg n v] at h
  have ha := disk_int (((continuous_const (y := (1:ℝ))).sub (diskPow_smooth (n+1)).continuous).mul
    (direction_smooth hg v).continuous)
  have hb := disk_int ((diskPow_smooth n).continuous.mul (normal_probe_smooth hg v).continuous)
  rw [integral_sub ha (hb.integrable.const_mul _),integral_const_mul,mul_assoc 2] at h
  exact sub_eq_zero.mp h

theorem diskPow_vanish :
    Tendsto (fun n : ℕ => ∫ x in D, (1-diskPow (n+1) x)*g x) atTop (𝓝 (∫ x in D, g x)) := by
  have he : Tendsto (fun n : ℕ => ∫ x in D, diskPow n x * g x) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
    refine ((diskPow_limit hg).div_atTop hh).congr' ?_
    filter_upwards with n
    exact mul_div_cancel_left₀ _ (by positivity)
  have hh := he.comp (tendsto_add_atTop_nat 1)
  have hc := (tendsto_const_nhds (x := (∫ x in D, g x))).sub hh
  rw [sub_zero] at hc
  refine hc.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,sub_mul,one_mul]
  exact (integral_sub (disk_int hg.continuous)
    (disk_int ((diskPow_smooth (n+1)).continuous.mul hg.continuous))).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenDirection -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

include hg in
theorem disk_divergence (v : ℂ) :
    (∫ z in D, direction g v z) = 2*π*boundaryMean (normalProbe g v) := by
  have he := (diskPow_limit (normal_probe_smooth hg v)).const_mul 2
  simp_rw [← diskPow_flux hg v] at he
  rw [mul_assoc]
  exact tendsto_nhds_unique (diskPow_vanish (direction_smooth hg v)) he

theorem boundary_add {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    boundaryMean (fun z => f z + g z) = boundaryMean f + boundaryMean g := by
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [mul_add,← surface_angle,← surface_angle,← surface_angle]
  exact integral_add (angle_integrable hf) (angle_integrable hg)

theorem normal_components (q σ : ℂ → ℝ) (z : ℂ) :
    normalProbe (fun x => q x * direction σ 1 x) 1 z +
      normalProbe (fun x => q x * direction σ Complex.I x) Complex.I z =
    q z * polarDerivative σ z := by
  have h : fderiv ℝ σ z z =
      z.re * direction σ 1 z + z.im * direction σ Complex.I z := by
    have ha := congrArg (fderiv ℝ σ z) (complex_split z)
    rw [map_add,map_smul,map_smul] at ha
    exact ha
  unfold polarDerivative normalProbe
  rw [h]
  simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenProduct -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

def greenField (q σ : ℂ → ℝ) (v x : ℂ) := q x * direction σ v x

include hq hσ
theorem green_smooth (v : ℂ) : ContDiff ℝ ∞ (greenField q σ v) :=
  hq.mul (direction_smooth hσ v)

theorem green_product (x : ℂ) :
    direction (greenField q σ 1) 1 x + direction (greenField q σ Complex.I) Complex.I x =
      q x * (Δ σ) x + mixedGradient q σ x := by
  unfold greenField
  rw [disk_product hq (direction_smooth hσ _),disk_product hq (direction_smooth hσ _),
    lap_direction hσ,mixedGradient]
  ring

theorem green_boundary :
    (∫ x in D, q x*(Δ σ) x + mixedGradient q σ x) =
      2*π*boundaryMean (fun z => q z * polarDerivative σ z) := by
  have h := green_smooth hq hσ
  simp_rw [← green_product hq hσ]
  rw [integral_add (disk_int (direction_smooth (h 1) 1).continuous)
      (disk_int (direction_smooth (h Complex.I) Complex.I).continuous),
    disk_divergence (h 1),disk_divergence (h Complex.I),← mul_add,
    ← boundary_add (normal_probe_smooth (h 1) 1).continuous
      (normal_probe_smooth (h Complex.I) Complex.I).continuous]
  exact congrArg (fun f => 2*π*boundaryMean f) (funext (normal_components q σ))

omit hσ in
theorem disk_green_self :
    lapMass q q = boundaryMean (fun z => q z * polarDerivative q z) - dirichlet q := by
  have he := green_boundary hq hq
  have hd := (direction_smooth hq 1).continuous
  have hi := (direction_smooth hq Complex.I).continuous
  have hm : Continuous (mixedGradient q q) := (hd.mul hd).add (hi.mul hi)
  rw [integral_add (disk_int (hq.continuous.mul (jet_lap_cont hq))) (disk_int hm)] at he
  change lapMass q q = _ - (2*π)⁻¹ * (∫ x in D, mixedGradient q q x)
  rw [lapMass,eq_sub_iff_add_eq,inv_mul_eq_div,← add_div,he]
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenCancellation -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

def wallMean (σ q : ℂ → ℝ) :=
  boundaryMean (fun z => q z * (1 + polarDerivative σ z))

theorem line_normal (hq' : ContDiff ℝ ∞ q) (u : ℝ) (z : ℂ) :
    polarDerivative (line flat q u) z = u * polarDerivative q z := by
  have he : line flat q u = fun z => u * q z := by funext x; simp [line,flat]
  rw [he]
  exact congrFun (disk_scale_direction hq' u z) z

theorem boundary_scale (q : ℂ → ℝ) (u : ℝ) :
    boundaryMean (fun z => u*q z) = u*boundaryMean q := by
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [mul_left_comm,← surface_angle q,← surface_angle (fun z => u*q z),integral_const_mul]

include hq
theorem wall_mean_line (u : ℝ) :
    wallMean (line flat q u) q =
      boundaryMean q + u*boundaryMean (fun z => q z * polarDerivative q z) := by
  unfold wallMean
  have he : (fun z => q z * (1 + polarDerivative (line flat q u) z)) =
      fun z => q z + u*(q z * polarDerivative q z) := by
    funext z
    rw [line_normal hq]
    ring
  rw [he,boundary_add hq.continuous
    (continuous_const.mul (hq.continuous.mul (polar_derivative_cont hq))),boundary_scale]

theorem lap_mass_line (u : ℝ) : lapMass (line flat q u) q = u*lapMass q q := by
  have he : line flat q u = fun z => u * q z := by funext z; simp [line,flat]
  rw [he,lapMass,lapMass]
  simp_rw [disk_scaled_lap hq, mul_left_comm (q _) u]
  rw [integral_const_mul,mul_div_assoc]

theorem disk_cancellation (u : ℝ) :
    lapMass (line flat q u) q / 6 - wallMean (line flat q u) q / 6 =
      -(u * dirichlet q + boundaryMean q)/6 := by
  rw [lap_mass_line hq,wall_mean_line hq,disk_green_self hq]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenPath -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

def expectedCorrection (q : ℂ → ℝ) (u : ℝ) :=
  lapMass (line flat q u) q / 6 - wallMean (line flat q u) q / 6

include hq
theorem expected_cont : Continuous (expectedCorrection q) := by
  unfold expectedCorrection
  simp_rw [disk_cancellation hq]
  fun_prop

theorem expected_integral :
    (∫ u in Ioc (0:ℝ) 1, expectedCorrection q u) = -constantTerm q := by
  let f := fun u : ℝ => -(u^2/2 * dirichlet q + u * boundaryMean q)/6
  have he (u : ℝ) (_ : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (expectedCorrection q u) u := by
    have h := hasDerivAt_id' u
    convert (((((h.pow 2).div_const 2).mul_const (dirichlet q)).add
      (h.mul_const (boundaryMean q))).neg.div_const 6) using 1
    rw [expectedCorrection,disk_cancellation hq]
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt he ((expected_cont hq).intervalIntegrable _ _)]
  unfold f constantTerm
  ring

theorem path_correction_int (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun u => firstCorrection (line flat q u) q t) (Ioc (0:ℝ) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (image_interval hq (σ := flat) contDiff_const ht)
  have he := (path_diagonal_int hq t).integrable.sub hi.integrable
  refine he.congr (Eventually.of_forall fun u => ?_)
  simp [explicitImage,pathDiagonal]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DiskGreenError -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)

def integratedError (q : ℂ → ℝ) (t : ℝ) :=
  ∫ u in Ioc (0:ℝ) 1, firstCorrection (line flat q u) q t - expectedCorrection q u

include hq
theorem integrated_error_eq (ht : t ∈ Ioo (0:ℝ) 1) :
    integratedError q t = pathCorrection q t + constantTerm q := by
  have hi : IntegrableOn (expectedCorrection q) (Ioc (0:ℝ) 1) :=
    ((expected_cont hq).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integratedError,integral_sub (path_correction_int hq ht) hi,
    expected_integral hq,sub_neg_eq_add,pathCorrection]

theorem disk_heat_iff (hz : fluxMean q = 0) :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2) ↔
      integratedError q =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  rw [disk_correction_iff hq hz]
  have h : integratedError q =ᶠ[𝓝[>] 0] (fun t => pathCorrection q t + constantTerm q) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact integrated_error_eq hq ht
  exact ⟨fun he => he.congr' h.symm EventuallyEq.rfl,fun he => he.congr' h EventuallyEq.rfl⟩

end DiskDet.Sobolev.DirichletHeat

end
end
