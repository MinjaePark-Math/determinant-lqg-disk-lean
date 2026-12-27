import DiskDet.FluxRayIdentity
import Mathlib.MeasureTheory.Integral.Gamma

/-! ## FluxBulkPolar -/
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

theorem radial_cubic (hk : 0 < k) :
    (∫ r in Ioi (0:ℝ), r^3 * fluxGaussian k (r^2)) = 8*k^2 := by
  have e := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3)
    (b := 1/(4*k)) (by norm_num) (by norm_num) (by positivity)
  rw [show (-(3+1)/2 : ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (by positivity),
    show ((3+1)/2 : ℝ) = 2 by norm_num,show Real.Gamma 2 = 1 by
      simp] at e
  norm_num [Real.rpow_ofNat] at e
  unfold fluxGaussian
  norm_num [Real.rpow_ofNat]
  rw [e]
  field_simp
  ring

theorem plane_quadratic (hk : 0 < k) :
    (∫ z : ℂ, ‖z‖^2 * fluxGaussian k (‖z‖^2)) = 16*π*k^2 := by
  let f := fun r : ℝ => r^3 * fluxGaussian k (r^2)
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
      rw [radial_cubic hk,setIntegral_const,smul_eq_mul,mul_one,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxBulkMoment -/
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

theorem gauss_mass (hk : 0 < k) (y : ℂ) :
    (∫ x : ℂ, fluxGaussian k (‖x-y‖^2)) = 4*π*k := by
  have e := shifted_gaussian (t := k/4) (by positivity) y
  rw [show 16*(k/4) = 4*k by ring, show 16*π*(k/4) = 4*π*k by ring] at e
  exact e

theorem gauss_integrable (hk : 0 < k) (y : ℂ) :
    Integrable (fun x : ℂ => fluxGaussian k (‖x-y‖^2)) := by
  by_contra h
  have e := gauss_mass hk y
  rw [integral_undef h] at e
  exact (show 0 < 4*π*k by positivity).ne e

theorem gauss_moment (hk : 0 < k) (y : ℂ) :
    (∫ x : ℂ, ‖x-y‖^2 * fluxGaussian k (‖x-y‖^2)) = 16*π*k^2 := by
  simp_rw [sub_eq_neg_add]
  rw [integral_add_left_eq_self (μ := volume)
    (fun z : ℂ => ‖z‖^2 * fluxGaussian k (‖z‖^2)) (-y), plane_quadratic hk]

theorem moment_integrable (hk : 0 < k) (y : ℂ) :
    Integrable (fun x : ℂ => ‖x-y‖^2 * fluxGaussian k (‖x-y‖^2)) := by
  by_contra h
  have e := gauss_moment hk y
  rw [integral_undef h] at e
  exact (show 0 < 16*π*k^2 by positivity).ne e

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxBulkPlane -/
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

def fluxBulk (s k : ℝ) (y x : ℂ) :=
  (-(1-k/s)/2)*(‖x-y‖^2 * fluxGaussian k (‖x-y‖^2) + 4*k*fluxGaussian k (‖x-y‖^2))

theorem bulk_integrable (hk : 0 < k) (s : ℝ) (y : ℂ) :
    Integrable (fluxBulk s k y) :=
  ((moment_integrable hk y).add ((gauss_integrable hk y).const_mul (4*k))).const_mul _

theorem bulk_plane (hk : 0 < k) (s : ℝ) (y : ℂ) :
    (∫ x : ℂ, fluxBulk s k y x) = -(1-k/s)*16*π*k^2 := by
  unfold fluxBulk
  rw [integral_const_mul, integral_add (moment_integrable hk y)
    ((gauss_integrable hk y).const_mul (4*k)), integral_const_mul, gauss_moment hk,gauss_mass hk]
  ring

theorem flux_bulk_split (hs : 0 < s) (s' : ℝ) (y x : ℂ) :
    fluxBulk s s' y x = fluxGaussian s' (‖x-y‖^2) *
      (fluxTail s s (‖x-y‖^2) 0 - fluxTail s s' (‖x-y‖^2) 0)/2 := by
  unfold fluxBulk fluxTail
  simp only [show ∀ a, fluxGaussian a 0 = 1 by simp [fluxGaussian]]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxBulkTime -/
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

def bulkTime (t s : ℝ) := -((t-s)*s)/t^3

theorem bulk_scaled (hs : s ∈ Ioo 0 t) :
    fluxScale (t-s) s * (∫ y in D, ∫ x : ℂ, fluxBulk s (fuse (t-s) s) y x) =
    bulkTime t s := by
  have ha := sub_pos.mpr hs.2
  have hp := hs.1
  have ht := lt_trans hp hs.2
  simp_rw [bulk_plane (fuse_pos ha hp)]
  rw [setIntegral_const,smul_eq_mul,show volume.real D = π by simp [Measure.real,D]]
  unfold fluxScale fuse bulkTime
  rw [sub_add_cancel]
  field_simp
  ring

theorem bulkTime_cont (t : ℝ) : Continuous (bulkTime t) := by
  unfold bulkTime
  fun_prop

theorem bulkTime_integral (ht : 0 < t) : (∫ s in Ioo 0 t, bulkTime t s) = -(1/6:ℝ) := by
  let p := fun s : ℝ => (s^3/3-t*s^2/2)/t^3
  have h (s : ℝ) (_ : s ∈ uIcc 0 t) : HasDerivAt p (bulkTime t s) s := by
    have e := hasDerivAt_id' s
    convert ((((e.pow 3).div_const 3).sub (((e.pow 2).const_mul t).div_const 2)).div_const
      (t^3)) using 1
    unfold bulkTime
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h ((bulkTime_cont t).intervalIntegrable 0 t)]
  unfold p
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallDecay -/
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

variable {b c r u : ℝ}
def wallFactor (s k b d : ℝ) := halfGaussian (16*s) b * fluxGaussian (4*k) d

theorem fluxGaussian_pos (s d : ℝ) : 0 < fluxGaussian s d := Real.exp_pos _

theorem fluxGaussian_le (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) :
    fluxGaussian k d ≤ fluxGaussian s d := by
  unfold fluxGaussian
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg
    (one_div_le_one_div_of_le (by positivity) (by linarith))) hd)

theorem flux_polynomial (hu : 0 ≤ u) :
    (1+u)^2 ≤ 16 * Real.exp (u/2) := by
  have e : 1+u ≤ 4 * Real.exp (u/4) := by linarith [Real.add_one_le_exp (u/4)]
  refine (pow_le_pow_left₀ (by positivity) e 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,show u/4+u/4 = u/2 by ring]
  norm_num

theorem wall_exp (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hb : b^2 ≤ 4*(d+B)) :
    Real.exp ((d+B)/(4*s)/2) * fluxGaussian k d * fluxGaussian s B ≤
      wallFactor s k b d := by
  have hs := hk.trans_le hks
  unfold wallFactor halfGaussian fluxGaussian
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hks hd, mul_le_mul_of_nonneg_left hb hk.le]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallEnvelope -/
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

variable {b c r u : ℝ}

def fluxEnvelope (s k d B : ℝ) :=
  (1+(d+B)/(4*s))^2 * fluxGaussian k d * fluxGaussian s B

theorem envelope_wall (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hb : b^2 ≤ 4*(d+B)) : fluxEnvelope s k d B ≤ 16 * wallFactor s k b d := by
  have hs := hk.trans_le hks
  have he := flux_polynomial (show 0 ≤ (d+B)/(4*s) by positivity)
  unfold fluxEnvelope
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (fluxGaussian_pos k d).le) (fluxGaussian_pos s B).le).trans ?_
  rw [mul_assoc 16, mul_assoc 16]
  exact mul_le_mul_of_nonneg_left (wall_exp hk hks hd hB hb) (by norm_num)

theorem tail_scalar (hu : 0 ≤ u) (hr : 0 < r) (hrs : r ≤ s) :
    |4*r*(1-u-r/s)| ≤ 4*s*(1+u)^2 := by
  have hs := hr.trans_le hrs
  have h : |1-u-r/s| ≤ (1+u)^2 := by
    rw [abs_le]
    constructor <;> nlinarith [div_nonneg hr.le hs.le, (div_le_one hs).mpr hrs]
  rw [abs_mul,abs_of_pos (show 0 < 4*r by positivity)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by positivity)

theorem fluxTail_bound (hr : 0 < r) (hrs : r ≤ s) (hd : 0 ≤ d) (hB : 0 ≤ B) (k : ℝ) :
    |fluxGaussian k d * fluxTail s r d B| ≤ 4*s * fluxEnvelope s k d B := by
  have hs := hr.trans_le hrs
  rw [fluxTail,abs_mul,abs_of_pos (fluxGaussian_pos _ _),abs_mul,
    abs_of_pos (fluxGaussian_pos _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (tail_scalar (by positivity) hr hrs)
    (fluxGaussian_le hr hrs hB) (fluxGaussian_pos _ _).le (by positivity))
    (fluxGaussian_pos _ _).le).trans_eq ?_
  unfold fluxEnvelope
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallCost -/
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

variable {b c r u : ℝ}

theorem fluxCost_bounds (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ fluxCost y x ∧ fluxCost y x ≤ 8*(‖x-y‖^2 + slack y * slack x) := by
  have hx' := slack_pos hx
  have hy' := slack_pos hy
  have e := ray_separation hx hy
  have h : slack y ≤ 1 := sub_le_self _ (sq_nonneg _)
  unfold rayPhase at e
  unfold fluxCost
  constructor
  · positivity
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖x-y‖),mul_pos hy' hx']

theorem density_scalar (hs : 0 < s) (hp : 0 ≤ d+B) (hc' : c ≤ 8*(d+B)) :
    c * |1-(d+B)/(4*s)| ≤ 32*s * (1+(d+B)/(4*s))^2 := by
  let u := (d+B)/(4*s)
  have hu : 0 ≤ u := div_nonneg hp (by positivity)
  have h : c ≤ 32*s*u := hc'.trans_eq (by unfold u;field_simp;ring)
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← abs_of_nonneg hu,← abs_mul]
  change |u * (1-u)| ≤ (1+u)^2
  rw [abs_le]
  constructor <;> nlinarith

theorem density_bound (hk : 0 < k) (hks : k ≤ s) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (hc' : c ≤ 8*(d+B)) :
    |c*fluxDensity s k d B| ≤ 32*s*fluxEnvelope s k d B := by
  have hs := hk.trans_le hks
  have he := fluxGaussian_le hk hks hB
  have habs : |fluxGaussian s B - fluxGaussian k B| ≤ fluxGaussian s B := by
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact sub_le_self _ (fluxGaussian_pos _ _).le
  rw [fluxDensity, abs_mul, abs_of_nonneg hc, abs_mul, abs_mul,
    abs_of_pos (fluxGaussian_pos _ _)]
  calc
    _ = (c*|1-(d+B)/(4*s)|) * fluxGaussian k d *
        |fluxGaussian s B - fluxGaussian k B| := by ring
    _ ≤ (32*s*(1+(d+B)/(4*s))^2) * fluxGaussian k d * fluxGaussian s B :=
      mul_le_mul (mul_le_mul_of_nonneg_right (density_scalar hs (add_nonneg hd hB) hc')
        (fluxGaussian_pos _ _).le) habs (abs_nonneg _)
        (mul_nonneg (by positivity) (fluxGaussian_pos _ _).le)
    _ = _ := by unfold fluxEnvelope;ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallInside -/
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

variable {b c r u : ℝ}

theorem flux_inside (hk : 0 < k) (hks : k ≤ s) (hx : x ∈ D) (hy : y ∈ D) :
    |fluxModel s k y x - fluxBulk s k y x| ≤
      192*s * wallFactor s k (slack y) (‖x-y‖^2) := by
  have hs := hk.trans_le hks
  have hB := (mul_pos (slack_pos hy) (slack_pos hx)).le
  have hd := sq_nonneg ‖x-y‖
  have ht := fluxTail_bound hs le_rfl hd hB k
  have hu := fluxTail_bound hk hks hd hB k
  obtain ⟨hc,hc'⟩ := fluxCost_bounds hx hy
  have hv := density_bound hk hks hd hB hc hc'
  have hw := envelope_wall hk hks hd hB (ray_separation hx hy)
  refine le_trans (b := 12*s*fluxEnvelope s k (‖x-y‖^2) (slack y*slack x)) ?_ ?_
  · rw [flux_bulk_split hs]
    unfold fluxModel rayAdjusted rayLift fluxPrimitive
    rw [abs_le] at ht hu hv ⊢
    constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,hv.1,hv.2]
  · linarith only [mul_le_mul_of_nonneg_left hw hs.le]

theorem outside_distance (hx : x ∉ D) (hy : y ∈ D) :
    slack y^2 ≤ 4 * (‖x-y‖^2 + 0) := by
  rw [D,mem_ball_zero_iff,not_lt] at hx
  have hp := (slack_pos hy).le
  have h : slack y ≤ 2*‖x-y‖ := by
    unfold slack
    nlinarith [norm_sub_norm_le x y,sq_nonneg (1-‖y‖)]
  exact (pow_le_pow_left₀ hp h 2).trans_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallOutside -/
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

variable {b c r u : ℝ}

theorem wall_nonneg (s k b d : ℝ) : 0 ≤ wallFactor s k b d :=
  mul_nonneg (Real.exp_pos _).le (fluxGaussian_pos _ _).le

theorem flux_outside (hk : 0 < k) (hks : k ≤ s) (hx : x ∉ D) (hy : y ∈ D) :
    |fluxBulk s k y x| ≤ 192*s * wallFactor s k (slack y) (‖x-y‖^2) := by
  have hs := hk.trans_le hks
  have hd := sq_nonneg ‖x-y‖
  have ht := fluxTail_bound hs le_rfl hd (le_refl 0) k
  have hu := fluxTail_bound hk hks hd (le_refl 0) k
  have hw := envelope_wall hk hks hd (le_refl 0) (outside_distance hx hy)
  have hp := mul_nonneg hs.le (wall_nonneg s k (slack y) (‖x-y‖^2))
  rw [flux_bulk_split hs]
  rw [abs_le] at ht hu ⊢
  constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,mul_le_mul_of_nonneg_left hw hs.le,hp]

theorem flux_global (hk : 0 < k) (hks : k ≤ s) (hy : y ∈ D) (x : ℂ) :
    ‖D.indicator (fluxModel s k y) x - fluxBulk s k y x‖ ≤
      (192*s*halfGaussian (16*s) (slack y)) * fluxGaussian (4*k) (‖x-y‖^2) := by
  rw [Real.norm_eq_abs,mul_assoc]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    exact flux_inside hk hks hx hy
  rw [indicator_of_notMem hx,zero_sub,abs_neg]
  exact flux_outside hk hks hx hy

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallColumn -/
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

theorem flux_column (hk : 0 < k) (hks : k ≤ s) (hy : y ∈ D) :
    ‖(∫ x in D, fluxModel s k y x) - ∫ x : ℂ, fluxBulk s k y x‖ ≤
      192*s*halfGaussian (16*s) (slack y) * (4*π*(4*k)) := by
  have hi : IntegrableOn (fluxModel s k y) D := disk_int (column_cont (model_cont s k) y)
  have hp : 0 < 4*k := by positivity
  rw [← integral_indicator measurableSet_ball,
    ← integral_sub (hi.integrable_indicator measurableSet_ball) (bulk_integrable hk s y),
    ← gauss_mass hp y, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((gauss_integrable hp y).const_mul _)
    (Eventually.of_forall (flux_global hk hks hy))

theorem wall_slack_integral (hs : 0 < s) :
    (∫ y in D, halfGaussian (16*s) (slack y)) ≤ π * (Real.sqrt π * (4*Real.sqrt s)) := by
  have hc : Continuous (halfGaussian (16*s)) := by unfold halfGaussian;fun_prop
  rw [slack_integral hc,halfGaussian_truncated (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),show Real.sqrt 16 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (imageTail_nonneg _)) Real.pi_pos.le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallTotal -/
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

theorem flux_total (hk : 0 < k) (hks : k ≤ s) :
    ‖pairMass (fluxModel s k) - ∫ y in D, ∫ x : ℂ, fluxBulk s k y x‖ ≤
      192*s*(π * (Real.sqrt π * (4*Real.sqrt s))) * (4*π*(4*k)) := by
  have hs := hk.trans_le hks
  have hc : Continuous (halfGaussian (16*s)) := by unfold halfGaussian;fun_prop
  have h₁ := integral_column_cont (model_cont s k) measurableSet_ball (Subset.refl D)
  have h₂ : Continuous (fun y => ∫ x : ℂ, fluxBulk s k y x) := by
    simp_rw [bulk_plane hk]
    exact continuous_const
  rw [pairMass,← integral_sub (disk_int h₁) (disk_int h₂)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (wall_slack_integral hs) (by positivity : 0 ≤ 192*s)) (by positivity : 0 ≤ 4*π*(4*k)))
  rw [← integral_const_mul,← integral_mul_const]
  apply norm_integral_le_of_norm_le (disk_int
    ((continuous_const.mul (hc.comp slack_smooth.continuous)).mul continuous_const))
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact flux_column hk hks hy

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallScale -/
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

theorem flux_scaled_error (hs : s ∈ Ioo 0 t) :
    ‖correctionIntegrand flat (fun _ => 1) t s - bulkTime t s‖ ≤
      768*Real.sqrt π*Real.sqrt t/t := by
  have hp := hs.1
  have ht := lt_trans hp hs.2
  have ha := sub_pos.mpr hs.2
  have he := flux_total (fuse_pos ha hp) (fuse_le ha hp)
  have h₀ : 0 ≤ fluxScale (t-s) s := by unfold fluxScale; positivity
  rw [correction_mass hs,← bulk_scaled hs,← mul_sub,norm_mul,
    Real.norm_eq_abs (fluxScale _ _),abs_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left he h₀).trans ?_
  calc
    _ = 768*Real.sqrt π*Real.sqrt s/t := by
      unfold fluxScale fuse
      rw [sub_add_cancel]
      field_simp
      ring
    _ ≤ _ := by gcongr; exact hs.2.le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallIntegral -/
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

theorem flat_correction_bound (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖firstCorrection flat (fun _ => 1) t - -(1/6)‖ ≤ 768*Real.sqrt π * Real.sqrt t := by
  have hp := ht.1
  have h := correction_integrable (σ := flat) (q := fun _ => 1) contDiff_const contDiff_const ht
  have hi : IntegrableOn (bulkTime t) (Ioo 0 t) :=
    ((bulkTime_cont t).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [firstCorrection,← bulkTime_integral hp,← integral_sub h hi]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) (fun s hs =>
    flux_scaled_error hs)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le hp.le,sub_zero,div_mul_cancel₀ _ hp.ne']

theorem flat_correction_asymptotic :
    (fun t => firstCorrection flat (fun _ => 1) t - -(1/6)) =O[𝓝[>] 0]
      (fun t : ℝ => t^(1/2:ℝ)) := by
  apply IsBigO.of_bound (768*Real.sqrt π)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs (Real.sqrt t),abs_of_nonneg (Real.sqrt_nonneg _)]
  exact flat_correction_bound ht

theorem flat_heat_expansion :
    hasExpansion (heat flat) (1/4) (-Real.sqrt π/4) (1/6) (1/2) := by
  refine (flat_diagonal_error.sub flat_correction_asymptotic).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FluxWallSpectrum -/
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

def flatContinuation := regularized ((1/4:ℝ) : ℂ) ((-Real.sqrt π/4:ℝ) : ℂ)
  ((1/6:ℝ) : ℂ) (heat flat)

theorem flat_continues : Continues (zeta flat) flatContinuation (1/2) :=
  heat_continues _ _ _ continuousOn_const (by norm_num) flat_heat_expansion.estimate

theorem flat_zeta_zero {Z : ℂ → ℂ} {δ : ℝ} (h : Continues (zeta flat) Z δ) :
    Z 0 = 1/6 := by
  rw [(h.germ flat_continues).eq_of_nhds,flatContinuation,regularized_value]
  norm_num

def flatDet := Real.exp (logFinitePart (heat flat) (1/4) (-Real.sqrt π/4) (1/6))

theorem flat_determinant : IsDeterminant flat flatDet :=
  determinant_from_heat continuousOn_const (by norm_num) flat_heat_expansion

theorem flat_determinant_unique : ∃! d, IsDeterminant flat d :=
  ⟨flatDet,flat_determinant,fun _ h => h.unique flat_determinant⟩

variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

theorem path_spectral_ratio
    (hr : hasExpansion (diskAverage hq) (areaChange q) (lengthChange q) (constantTerm q) (1/2))
    (R : ℝ) : IsRelativeDeterminant q R ↔
      0 < R ∧ Real.log R = -dirichlet q / 6 - boundaryMean q / 3 :=
  spectral_ratio_iff hq flat_heat_expansion hr R

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ZetaShiftContinuation -/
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

variable {σ : ℂ → ℝ} {δ : ℝ} {F : ℂ → ℂ}
variable (hσ : ContinuousOn σ (closedBall 0 1))

def shiftedZeta (c : ℝ) (F : ℂ → ℂ) (s : ℂ) := Complex.exp ((2:ℂ)*c*s) * F s

theorem scale_analytic (c : ℝ) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => Complex.exp ((2:ℂ)*c*z)) s :=
  (analyticAt_const.mul analyticAt_id).cexp

include hσ in
theorem shift_continues (h : Continues (zeta σ) F δ) (c : ℝ) :
    Continues (zeta (shift σ c)) (shiftedZeta c F) δ := by
  refine ⟨h.width,?_,?_,(scale_analytic c 0).mul h.regular⟩
  · intro z hz
    rw [shiftedZeta,zeta_shifted hσ c z hz,h.agrees z hz]
  intro z hz
  exact (scale_analytic c z).meromorphicAt.mul (h.domain z hz)

theorem shiftedZeta_deriv (h : AnalyticAt ℂ F 0) (c : ℝ) :
    deriv (shiftedZeta c F) 0 = 2*c*F 0 + deriv F 0 := by
  have e := (((hasDerivAt_id' (0:ℂ)).const_mul ((2:ℂ)*c)).cexp).mul h.differentiableAt.hasDerivAt
  unfold shiftedZeta
  simpa using e.deriv

theorem shiftedZeta_zero (F : ℂ → ℂ) (c : ℝ) :
    shiftedZeta c F 0 = F 0 := by simp [shiftedZeta]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ZetaShiftDeterminant -/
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

variable {σ : ℂ → ℝ} {δ : ℝ} {F : ℂ → ℂ}
variable (hσ : ContinuousOn σ (closedBall 0 1))

include hσ in
theorem determinant_shift {d a : ℝ} (hd : IsDeterminant σ d)
    (h : Continues (zeta σ) F δ) (hz : F 0 = (a:ℂ)) (c : ℝ) :
    IsDeterminant (shift σ c) (d*Real.exp (-(2*c*a))) := by
  obtain ⟨hp,G,η,hG,hg⟩ := hd
  refine ⟨mul_pos hp (Real.exp_pos _),_,_,shift_continues hσ h c,?_⟩
  rw [shiftedZeta_deriv h.regular,hz,h.derivative hG,hg,Real.log_mul hp.ne'
    (Real.exp_pos _).ne',Real.log_exp]
  push_cast
  ring

theorem flat_shift (c : ℝ) : shift flat c = fun _ => c := by
  funext x
  simp [shift,flat]

theorem constant_continues (c : ℝ) :
    Continues (zeta (fun _ => c)) (shiftedZeta c flatContinuation) (1/2) := by
  rw [← flat_shift]
  exact shift_continues continuousOn_const flat_continues c

theorem constant_determinant (c : ℝ) :
    IsDeterminant (fun _ => c) (flatDet * Real.exp (-c/3)) := by
  have e := determinant_shift (σ := flat) continuousOn_const flat_determinant flat_continues
    (a := 1/6) (by rw [flat_zeta_zero flat_continues];norm_num) c
  rwa [flat_shift,show -(2*c*(1/6)) = -c/3 by ring] at e

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ZetaShiftRatio -/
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

variable {σ : ℂ → ℝ} {δ : ℝ} {F : ℂ → ℂ}
variable (hσ : ContinuousOn σ (closedBall 0 1))

theorem constant_zeta_zero (c : ℝ) (h : Continues (zeta (fun _ => c)) F δ) :
    F 0 = 1/6 := by
  rw [(h.germ (constant_continues c)).eq_of_nhds,shiftedZeta_zero,
    flat_zeta_zero flat_continues]

theorem constant_ratio (c : ℝ) :
    IsRelativeDeterminant (fun _ => c) (Real.exp (-c/3)) :=
  ⟨flatDet,_,flat_determinant,constant_determinant c,
    (mul_div_cancel_left₀ _ flat_determinant.1.ne').symm⟩

theorem constant_ratio_iff (c R : ℝ) : IsRelativeDeterminant (fun _ => c) R ↔
    0 < R ∧ Real.log R = -dirichlet (fun _ => c) / 6 - boundaryMean (fun _ => c) / 3 := by
  have e : dirichlet (fun _ => c) = 0 := by simp [dirichlet]
  rw [e,boundaryMean,Real.circleAverage_const]
  constructor
  · intro h
    rw [h.unique (constant_ratio c),Real.log_exp]
    exact ⟨Real.exp_pos _,by ring⟩
  rintro ⟨hp,h⟩
  rw [← Real.exp_log hp,show Real.log R = -c/3 by linarith]
  exact constant_ratio c

theorem constant_anomaly (c : ℝ) :
    IsRelativeDeterminant (fun _ => c) (energyDet (fun _ => c)) := by
  rw [constant_ratio_iff,energyDet,Real.log_exp]
  exact ⟨Real.exp_pos _,rfl⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathJets -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → ℂ → ℝ} (hW : ContDiff ℝ ∞ (Function.uncurry W))
variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)

include hW
theorem family_smooth (r : E) : ContDiff ℝ ∞ (W r) :=
  hW.comp (contDiff_const.prodMk contDiff_id)

theorem family_derivative :
    ContDiff ℝ ∞ (fun p : E × ℂ => fderiv ℝ (W p.1) p.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : E × ℂ => W p.1)) :=
    hW.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem family_second :
    ContDiff ℝ ∞ (fun p : E × ℂ => fderiv ℝ (fderiv ℝ (W p.1)) p.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : E × ℂ => fderiv ℝ (W p.1))) :=
    (family_derivative hW).comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem family_gradient :
    Continuous (fun p : E × ℂ => gradientSq (W p.1) p.2) := by
  have h := (family_derivative hW).continuous
  exact ((h.clm_apply continuous_const).pow 2).add ((h.clm_apply continuous_const).pow 2)

theorem family_lap :
    Continuous (fun p : E × ℂ => (Δ (W p.1)) p.2) := by
  have h := (family_second hW).continuous
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
    ((h.clm_apply continuous_const).clm_apply continuous_const)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathBounds -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → ℂ → ℝ} (hW : ContDiff ℝ ∞ (Function.uncurry W))
variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)

theorem family_bounds {V : ℝ → ℂ → ℝ} (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (hp : ∀ r ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall (0:ℂ) 1, 0 < V r z) :
    ∃ M, ∀ r ∈ Icc (0:ℝ) 1, OpticalBounds (V r) M := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn ((show (Icc (0:ℝ) 1).Nonempty from nonempty_Icc.mpr zero_le_one).prod
    (show (closedBall (0:ℂ) 1).Nonempty from nonempty_closedBall.mpr zero_le_one)) hv.continuous.continuousOn
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (family_derivative hv).continuous.continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn 
    (f := fun p : ℝ × ℂ => fderiv ℝ (fderiv ℝ (V p.1)) p.2)
    (family_second (W := V) hv).continuous.continuousOn
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (family_lap hv).continuousOn
  obtain ⟨F,hF⟩ := hk.exists_bound_of_continuousOn (family_gradient hv).continuousOn
  let M := max 1 (max (1/V u.1 u.2) (max A (max B (max C (max L F)))))
  have ha : 1 ≤ M := le_max_left _ _
  have hm := zero_lt_one.trans_le ha
  refine ⟨M,fun r hr => ⟨family_smooth hv r,ha,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z hz
    refine le_trans ?_ (hmin (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩))
    change 1/M ≤ V u.1 u.2
    rw [div_le_iff₀ hm,mul_comm,← div_le_iff₀ (hp _ hu.1 _ hu.2)]
    unfold M
    simp
  · intro z hz
    exact ((le_abs_self _).trans (hA _ (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩))).trans (by unfold M; simp)
  · intro z hz
    exact (hB _ (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩)).trans (by unfold M; simp)
  · intro z hz
    exact (hC _ (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩)).trans (by unfold M; simp)
  · intro z hz
    exact (hL _ (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩)).trans (by unfold M; simp)
  · intro z hz
    exact (hF _ (show (r,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall 0 1 from ⟨hr,ball_subset_closedBall hz⟩)).trans (by unfold M; simp)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathUniform -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → ℂ → ℝ} (hW : ContDiff ℝ ∞ (Function.uncurry W))
variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)

include hq hσ
theorem optical_line : ContDiff ℝ ∞ (Function.uncurry (line σ q)) :=
  (hσ.comp contDiff_snd).add (contDiff_fst.mul (hq.comp contDiff_snd))

theorem optical_path :
    ContDiff ℝ ∞ (Function.uncurry (fun r => metricRoot (line σ q r))) :=
  (optical_line hq hσ).exp

theorem optical_path_bounds :
    ∃ M, ∀ r ∈ Icc (0:ℝ) 1, OpticalBounds (metricRoot (line σ q r)) M :=
  family_bounds (optical_path hq hσ) (fun _ _ _ _ => metricRoot_pos _ _)

theorem explicit_uniform :
    ∃ C : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1,
      ‖localHeat (line_cont hσ.continuous.continuousOn hq.continuous.continuousOn r) q t -
        explicitImage (line σ q r) q t‖ ≤ C * Real.sqrt t := by
  obtain ⟨M,hM⟩ := optical_path_bounds hq hσ
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  refine ⟨pairCost M K,fun t ht r hr => ?_⟩
  have hr' := family_smooth (optical_line hq hσ) r
  rw [explicitImage,← corrected_physical hq hr' ht]
  exact correction_physical hq hr' (hM r hr) (fun z hz => hK z (ball_subset_closedBall hz)) ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathPhase -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → ℂ → ℝ} (hW : ContDiff ℝ ∞ (Function.uncurry W))
variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)

variable {V : ℝ → ℂ → ℝ} (hv : ContDiff ℝ ∞ (Function.uncurry V))
variable {Ω : Type} [MeasurableSpace Ω] {R T B : Ω → ℝ} {Y X : Ω → ℂ}
variable (hr : Measurable R) (ht : Measurable T) (hb : Measurable B)
variable (hy : Measurable Y) (hx : Measurable X)

def pathPhase (V : ℝ → ℂ → ℝ) (p : ℝ × ℝ × ℂ) := opticalPhase (V p.1) p.2.1 p.2.2

include hv in
theorem phase_joint : ContDiff ℝ ∞ (Function.uncurry (pathPhase V)) := by
  unfold Function.uncurry pathPhase opticalPhase rayPhase
  have h₁ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℂ) × ℂ => V p.1.1 p.2) :=
    hv.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have h₂ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℂ) × ℂ => V p.1.1 p.1.2.2) :=
    hv.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.snd)
  exact (h₁.mul h₂).mul ((ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_fst.snd.snd)).add
    (contDiff_fst.snd.fst.mul (slack_smooth.comp contDiff_snd)))

include hv hr hb hy hx in
theorem phase_meas :
    Measurable (fun i => opticalPhase (V (R i)) (B i) (Y i) (X i)) :=
  (phase_joint hv).continuous.measurable.comp ((hr.prodMk (hb.prodMk hy)).prodMk hx)

include hv hr ht hb hy hx in
theorem ray_meas :
    Measurable (fun i => opticalRay (V (R i)) (T i) (B i) (Y i) (X i)) := by
  have hw := hv.continuous.measurable
  exact (((hw.comp (hr.prodMk hx)).mul (hw.comp (hr.prodMk hy))).div
    (measurable_const.mul ht)).mul
      (((measurable_const.div (measurable_const.mul ht)).neg.mul
        (phase_meas hv hr hb hy hx)).exp)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathFault -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : E → ℂ → ℝ} (hW : ContDiff ℝ ∞ (Function.uncurry W))
variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)

variable {V : ℝ → ℂ → ℝ} (hv : ContDiff ℝ ∞ (Function.uncurry V))
variable {Ω : Type} [MeasurableSpace Ω] {R T B : Ω → ℝ} {Y X : Ω → ℂ}
variable (hr : Measurable R) (ht : Measurable T) (hb : Measurable B)
variable (hy : Measurable Y) (hx : Measurable X)

include hv hr ht hb hy hx in
theorem fault_meas :
    Measurable (fun i => rayFault (V (R i)) (T i) (B i) (Y i) (X i)) := by
  have hm := (hr.prodMk (hb.prodMk hy)).prodMk hx
  have hl := (family_lap (phase_joint hv)).measurable.comp hm
  have hg := (family_gradient (phase_joint hv)).measurable.comp hm
  have hw := (hv.continuous.measurable.comp (hr.prodMk hx)).pow_const 2
  have hray := ray_meas hv hr ht hb hy hx
  have hp := phase_meas hv hr hb hy hx
  have he := (measurable_const (a := (4:ℝ))).mul hw
  have hfinal := (hray.div hw).mul (((hl.sub he).div ((measurable_const (a := (4:ℝ))).mul ht)).sub
    ((hg.sub (he.mul hp)).div ((measurable_const (a := (16:ℝ))).mul (ht.pow_const 2))))
  exact hfinal

include hv hr ht hy hx in
theorem optical_meas :
    Measurable (fun i => opticalImage (V (R i)) (fun _ => 1) (T i) (Y i) (X i)) :=
  measurable_const.mul ((ray_meas hv hr ht measurable_const hy hx).sub
    (ray_meas hv hr ht (slack_smooth.continuous.measurable.comp hy) hy hx))

include hq hσ hr ht hy hx in
theorem imageFault_meas :
    Measurable (fun i => imageFault (line σ q (R i)) q (T i) (Y i) (X i)) :=
  (hq.continuous.measurable.comp hy).mul
    ((fault_meas (optical_path hq hσ) hr ht measurable_const hy hx).sub
      (fault_meas (optical_path hq hσ) hr ht (slack_smooth.continuous.measurable.comp hy) hy hx))

end DiskDet.Sobolev.DirichletHeat

end
end
