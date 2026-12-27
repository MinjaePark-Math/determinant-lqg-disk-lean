import DiskDet.QuarticTimeComparison
import Mathlib.Analysis.Meromorphic.Order

/-! ## QuarticTimePerimeter -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

theorem image_error :
    (fun t => heat flat t - kernelDiagonal flatImage t) =O[𝓝[>] 0]
      (fun t : ℝ => t^(-(1/4:ℝ))) := by
  apply IsBigO.of_bound imageConstant
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hp := ht.1
  rw [Real.norm_eq_abs,abs_sub_comm,Real.rpow_neg hp.le,
    Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,
    show t^(1/4:ℝ) = Real.sqrt (Real.sqrt t) by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      norm_num]
  exact image_compare ht

theorem perimeter_expansion :
    hasExpansion (heat flat) (1/4) (-Real.sqrt π/4) 0 (-(1/4)) := by
  have hb : (fun t : ℝ => t^(1/2:ℝ)) =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/4:ℝ))) := by
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have hp := ht.1
    rw [one_mul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_ge hp ht.2.le (by norm_num)
  have he := flatImage_expansion
  unfold hasExpansion at he ⊢
  exact (image_error.add (he.trans hb)).congr' (Eventually.of_forall fun t => by ring)
    EventuallyEq.rfl

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeBoundary -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

theorem perimeter_limit : Tendsto (fun t : ℝ => Real.sqrt t * (heat flat t - 1/(4*t)))
    (𝓝[>] 0) (𝓝 (-Real.sqrt π/4)) := by
  have h := perimeter_expansion
  unfold hasExpansion at h
  have he : Tendsto (fun t : ℝ => t^(1/2:ℝ) * t^(-(1/4:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t^(1/4:ℝ)) := Real.continuous_rpow_const (by norm_num)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← Real.rpow_add (show 0 < t from ht)]
    norm_num
  have hh := ((isBigO_refl (fun t : ℝ => t^(1/2:ℝ)) (𝓝[>] 0)).mul h).trans_tendsto he
  rw [← tendsto_sub_nhds_zero_iff]
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [← Real.sqrt_eq_rpow]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PerimeterPoleDomain -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

def rimCoefficient : ℂ := ↑(-Real.sqrt π / 4 : ℝ)

def perimeterMellin := _root_.mellin (subtracted (1/4) rimCoefficient 0 (heat flat))

theorem perimeter_estimate :
    remainderEstimate (1/4) rimCoefficient 0 (heat flat) (-(1/4)) := by
  simpa only [rimCoefficient,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_zero,Complex.ofReal_neg] using perimeter_expansion.estimate

theorem perimeterMellin_analytic {z : ℂ} (hz : 1/4 < z.re) :
    AnalyticAt ℂ perimeterMellin z := by
  obtain ⟨K,_,h⟩ := heat_large flat_cont
  refine remainder_analytic (1/4) rimCoefficient 0 (K := K) (minMax_pos flat_cont 0)
    (fun _ ht => (heat_derivative flat_cont ht).1.continuousAt.continuousWithinAt)
    (fun t ht => ?_) perimeter_estimate (by rwa [neg_neg])
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive flat_cont (zero_lt_one.trans_le ht))]
  exact h t ht

def perimeterZeta := regularized (1/4) rimCoefficient 0 (heat flat)

theorem perimeterZeta_agrees {z : ℂ} (hz : 1 < z.re) :
    perimeterZeta z = zeta flat z :=
  regularized_heat _ _ _ flat_cont hz

theorem perimeterZeta_meromorphic :
    MeromorphicOn perimeterZeta {z : ℂ | 1/4 < z.re} :=
  fun _ hz => regularized_meromorphic _ _ _ (perimeterMellin_analytic hz)

theorem perimeterZeta_analytic {z : ℂ} (hz : 1/4 < z.re) (h : z ≠ 1) (h' : z ≠ 1/2) :
    AnalyticAt ℂ perimeterZeta z :=
  regularized_analytic _ _ _ (perimeterMellin_analytic hz) h h'

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PerimeterPoleRemove -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

def perimeterNumerator (z : ℂ) := ((z-1)*(z-1/2)*perimeterMellin z +
    (z-1/2)*(1/4) + (z-1)*rimCoefficient) * (Complex.Gamma z)⁻¹

theorem numerator_analytic {z : ℂ} (hz : 1/4 < z.re) :
    AnalyticAt ℂ perimeterNumerator z := by
  have ha : AnalyticAt ℂ (fun w => w-1) z := analyticAt_id.fun_sub analyticAt_const
  have hb : AnalyticAt ℂ (fun w => w-1/2) z := analyticAt_id.fun_sub analyticAt_const
  exact ((((ha.fun_mul hb).fun_mul (perimeterMellin_analytic hz)).fun_add
    (hb.fun_mul analyticAt_const)).fun_add (ha.fun_mul analyticAt_const)).fun_mul
    (reciprocal_analytic z)

theorem numerator_identity {z : ℂ} (h : z ≠ 1) (h' : z ≠ 1/2) :
    (z-1)*(z-1/2)*perimeterZeta z = perimeterNumerator z := by
  have hn := sub_ne_zero.mpr h
  have hm := sub_ne_zero.mpr h'
  simp only [perimeterZeta,regularized,finitePart,zero_mul,add_zero,perimeterNumerator,perimeterMellin]
  rw [← mul_assoc]
  congr 1
  rw [mul_add,mul_add,mul_assoc (z-1) (z-1/2) (rimCoefficient / _),
    mul_div_cancel₀ _ hm,mul_comm (z-1) (z-1/2),
    mul_assoc (z-1/2) (z-1) ((1/4)/(z-1)),mul_div_cancel₀ _ hn]

theorem numerator_one : perimeterNumerator 1 = 1/8 := by
  simp [perimeterNumerator,Complex.Gamma_one]
  ring

theorem sqrt_gamma : Complex.Gamma (1/2) = ↑(Real.sqrt π) := by
  rw [Complex.Gamma_one_half_eq,Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

theorem numerator_half : perimeterNumerator (1/2) = 1/8 := by
  have hp : (↑(Real.sqrt π):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [perimeterNumerator,rimCoefficient,sub_self,mul_zero,zero_mul,zero_add,sqrt_gamma,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PerimeterPoleSimple -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

def poleValue (w z : ℂ) := perimeterNumerator z / (z-w)

theorem poleValue_analytic {u w : ℂ} (hu : 1/4 < u.re) (h : u ≠ w) :
    AnalyticAt ℂ (poleValue w) u :=
  (numerator_analytic hu).fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr h)

theorem poleValue_near {u w : ℂ} (h : u ≠ w)
    (hp : (u = 1 ∧ w = 1/2) ∨ (u = 1/2 ∧ w = 1)) :
    ∀ᶠ z in 𝓝[≠] u, (z-u) * perimeterZeta z = poleValue w z := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)] with z hz hw
  have hn : z ≠ w := hw
  have hm : z ≠ u := hz
  rw [poleValue,eq_div_iff (sub_ne_zero.mpr hn),mul_right_comm]
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact numerator_identity hm hn
  · rw [mul_comm (z-1/2)]
    exact numerator_identity hn hm

theorem perimeter_order {u w : ℂ} (hu : 1/4 < u.re) (h : u ≠ w)
    (hp : (u = 1 ∧ w = 1/2) ∨ (u = 1/2 ∧ w = 1)) (hv : poleValue w u ≠ 0) :
    meromorphicOrderAt perimeterZeta u = ((-1:ℤ) : WithTop ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (perimeterZeta_meromorphic u hu)).mpr
  refine ⟨poleValue w,poleValue_analytic hu h,hv,?_⟩
  filter_upwards [poleValue_near h hp,self_mem_nhdsWithin] with z he hz
  rw [zpow_neg_one,smul_eq_mul,← he,inv_mul_cancel_left₀ (sub_ne_zero.mpr (show z ≠ u from hz))]

theorem perimeter_pole {u w : ℂ} (hu : 1/4 < u.re) (h : u ≠ w)
    (hp : (u = 1 ∧ w = 1/2) ∨ (u = 1/2 ∧ w = 1)) :
    Tendsto (fun z => (z-u)*perimeterZeta z) (𝓝[≠] u) (𝓝 (poleValue w u)) :=
  (poleValue_analytic hu h).continuousAt.continuousWithinAt.tendsto.congr' ((poleValue_near h hp).mono fun _ he => he.symm)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PerimeterPoleResidues -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

theorem value_at_area : poleValue (1/2) 1 = 1/4 := by
  rw [poleValue,numerator_one]
  norm_num

theorem value_at_boundary : poleValue 1 (1/2) = -1/4 := by
  rw [poleValue,numerator_half]
  norm_num

theorem simple_area : meromorphicOrderAt perimeterZeta 1 = ((-1:ℤ) : WithTop ℤ) :=
  perimeter_order (w := 1/2) (by norm_num) (by norm_num) (.inl ⟨rfl,rfl⟩)
    (by rw [value_at_area]; norm_num)

theorem simple_boundary : meromorphicOrderAt perimeterZeta (1/2) = ((-1:ℤ) : WithTop ℤ) :=
  perimeter_order (w := 1) (by norm_num) (by norm_num) (.inr ⟨rfl,rfl⟩)
    (by rw [value_at_boundary]; norm_num)

theorem area_residue : Tendsto (fun z => (z-1)*perimeterZeta z)
    (𝓝[≠] 1) (𝓝 (1/4)) := by
  rw [← value_at_area]
  exact perimeter_pole (by norm_num) (by norm_num) (.inl ⟨rfl,rfl⟩)

theorem boundary_residue : Tendsto (fun z => (z-1/2)*perimeterZeta z)
    (𝓝[≠] (1/2)) (𝓝 (-1/4)) := by
  rw [← value_at_boundary]
  exact perimeter_pole (by norm_num) (by norm_num) (.inr ⟨rfl,rfl⟩)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimRadial -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

def surfaceValue (q : ℂ → ℝ) (x : ℂ) := q (‖x‖⁻¹ • x)

include hq in
theorem surface_meas : Measurable (surfaceValue q) :=
  hq.continuous.measurable.comp (measurable_id.norm.inv.smul measurable_id)

include hq in
theorem surface_deviation : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ D, ‖q x - surfaceValue q x‖ ≤ K * slack x := by
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn
    (hq.continuous_fderiv (by simp)).continuousOn
  have hp := (norm_nonneg _).trans (hK 0 (mem_closedBall_self zero_le_one))
  refine ⟨K,hp,fun x hx => ?_⟩
  by_cases h : x = 0
  · simpa [surfaceValue,h,slack] using hp
  have hh := norm_pos_iff.mpr h
  let w := ‖x‖⁻¹ • x
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_cancel₀ hh.ne']
  have hu : w ∈ closedBall 0 1 := by simp [hw]
  refine ((convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hq.differentiable (by simp) z) hK hu (ball_subset_closedBall hx)).trans
    (mul_le_mul_of_nonneg_left ?_ hp)
  have he : x-w = (‖x‖-1) • w := by
    rw [sub_smul,one_smul,show ‖x‖ • w = x from smul_inv_smul₀ hh.ne' x]
  rw [D,mem_ball_zero_iff] at hx
  rw [he,norm_smul,hw,mul_one,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hx),slack]
  nlinarith

theorem surface_polar (q : ℂ → ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    surfaceValue q (Complex.polarCoord.symm p) = q (circleMap 0 1 p.2) := by
  rw [surfaceValue,Complex.norm_polarCoord_symm,abs_of_pos hp,Complex.polarCoord_symm_apply,
    Complex.ofReal_cos,Complex.ofReal_sin,← Complex.exp_mul_I,circleMap]
  simp [Complex.real_smul,hp.ne']

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimAngular -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

theorem surface_angle (q : ℂ → ℝ) :
    (∫ u in Ioo (-π) π, q (circleMap 0 1 u)) = 2*π*boundaryMean q := by
  rw [boundaryMean,Real.circleAverage_eq_integral_add (-π),smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun θ => q (circleMap 0 1 θ)),
    zero_add,show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0)]

theorem surface_integral (q : ℂ → ℝ) (g : ℝ → ℝ) :
    (∫ z in D, g (slack z) * surfaceValue q z) = (∫ z in D, g (slack z)) * boundaryMean q := by
  let k : ℝ → ℝ := fun u => q (circleMap 0 1 u)
  let f := (Iio (1:ℝ)).indicator (fun r => r * g (1-r^2))
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, f p.1 * k p.2 := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have he : Complex.polarCoord.symm p ∈ D ↔ p.1 < 1 := by
        rw [D,mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hpos]
      by_cases h : p.1 < 1
      · simp only [k,f,indicator_of_mem (he.mpr h),indicator_of_mem (show p.1 ∈ Iio 1 from h),
          slack,Complex.norm_polarCoord_symm,abs_of_pos hpos,smul_eq_mul,surface_polar q p hpos,mul_assoc]
      · simp only [f,indicator_of_notMem (mt he.mp h),
          indicator_of_notMem (show p.1 ∉ Iio 1 from h),smul_zero,zero_mul]
    _ = _ := by
      rw [Measure.volume_eq_prod,setIntegral_prod_mul]
      unfold f k
      rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,surface_angle,slack_polar]
      ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimMoment -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

theorem halfGaussian_first (ht : 0 < t) :
    (∫ u in Ioc (0:ℝ) 1, halfGaussian t u * u) ≤ 2*t := by
  have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
  have hd (u : ℝ) : HasDerivAt (fun v => -(2*t) * halfGaussian t v) (halfGaussian t u*u) u := by
    have h := ((((hasDerivAt_id' u).pow 2).const_mul (-(1/(4*t)))).exp).const_mul (-(2*t))
    convert h using 1
    unfold halfGaussian
    norm_num
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) ((hc.mul continuous_id').intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,
    show halfGaussian t 0 = 1 by simp [halfGaussian]] at he
  rw [he]
  have h : 0 ≤ halfGaussian t 1 := (Real.exp_pos _).le
  nlinarith

theorem rim_loss (ht : 0 < t) :
    (∫ y in D, halfGaussian t (slack y)*slack y) ≤ π*(2*t) := by
  have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
  rw [slack_integral (g := fun u => halfGaussian t u * u) (hc.mul continuous_id')]
  exact mul_le_mul_of_nonneg_left (halfGaussian_first ht) Real.pi_pos.le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimEstimate -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

def rimMoment (q : ℂ → ℝ) (t : ℝ) := ∫ y in D, halfGaussian t (slack y) * q y

include hq in
theorem rim_angular_bound (t : ℝ)
    (hk : ∀ x ∈ D, ‖q x - surfaceValue q x‖ ≤ K * slack x) :
    ‖rimMoment q t - (∫ y in D, halfGaussian t (slack y)) * boundaryMean q‖ ≤
      K * (∫ y in D, halfGaussian t (slack y) * slack y) := by
  let f := fun y => halfGaussian t (slack y)
  have hf : Continuous f := by
    have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
    exact hc.comp slack_smooth.continuous
  have hi := disk_int (hf.mul hq.continuous)
  have he : IntegrableOn (fun y => f y * surfaceValue q y) D := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
      hq.continuous.continuousOn
    apply (disk_int (hf.norm.mul (continuous_const (y := B)))).mono'
      (hf.measurable.mul (surface_meas hq)).aestronglyMeasurable
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold surfaceValue
    apply hB
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases h : y = 0
    · simp [h]
    · exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)).le
  rw [rimMoment,← surface_integral q (halfGaussian t),← integral_const_mul]
  change ‖(∫ y in D, f y * q y) - (∫ y in D, f y * surfaceValue q y)‖ ≤ _
  rw [← integral_sub hi he]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hi.sub he).norm
    (disk_int (continuous_const.mul (hf.mul slack_smooth.continuous))) measurableSet_ball ?_)
  intro y hy
  have hp : 0 ≤ f y := (Real.exp_pos _).le
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (hk y hy) hp).trans_eq (mul_left_comm _ _ _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimDiagonal -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

def testedImage (q : ℂ → ℝ) := diskImage (fun _ => 1/4) q

theorem testedImage_value (q : ℂ → ℝ) (t : ℝ) (y x : ℂ) :
    testedImage q t y x = q y * flatImage t y x := by
  unfold testedImage flatImage diskImage
  ring

include hq in
theorem testedImage_integral (t : ℝ) :
    kernelDiagonal (testedImage q) t = averageArea q / t - rimMoment q t / (4*π*t) := by
  have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
  have he : ∀ y, testedImage q t y y = (q y - halfGaussian t (slack y) * q y) * (1/(4*π*t)) := by
    intro y
    rw [testedImage_value,flatImage_diagonal]
    ring
  unfold kernelDiagonal
  simp_rw [he]
  rw [integral_mul_const,integral_sub (disk_int hq.continuous)
    (disk_int (f := fun y => halfGaussian t (slack y)*q y)
      ((hc.comp slack_smooth.continuous).mul hq.continuous)),averageArea,rimMoment]
  ring

include hq in
theorem testedImage_difference (ht : 0 < t) (hp : 0 ≤ K)
    (hk : ∀ x ∈ D, ‖q x - surfaceValue q x‖ ≤ K * slack x) :
    ‖kernelDiagonal (testedImage q) t - averageArea q / t -
      (kernelDiagonal flatImage t - (1/4)/t) * boundaryMean q‖ ≤ K/2 := by
  have h := (rim_angular_bound hq t hk).trans
    (mul_le_mul_of_nonneg_left (rim_loss ht) hp)
  have ha : averageArea (fun _ => 1) = 1/4 := by
    rw [averageArea,setIntegral_const,smul_eq_mul,mul_one,show volume.real D = π by simp [Measure.real,D]]
    field_simp
  have he := testedImage_integral (q := fun _ => 1) contDiff_const t
  rw [ha,rimMoment] at he
  simp only [mul_one] at he
  change kernelDiagonal flatImage t = _ at he
  rw [testedImage_integral hq,he]
  convert (div_le_iff₀ (show 0 < 4*π*t by positivity)).mpr
    (h.trans_eq (show K*(π*(2*t)) = K/2*(4*π*t) by ring)) using 1
  have hd (z : ℝ) : ‖z‖/(4*π*t) = ‖-(z/(4*π*t))‖ := by
    rw [norm_neg,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*t)]
  rw [hd]
  congr 1
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimRows -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

open HarmonicMass

include hq in
theorem testedImage_cont (t : ℝ) : Continuous (Function.uncurry (testedImage q t)) :=
  (image_smooth contDiff_const hq t).continuous

theorem tested_coord (t : ℝ) (i : ℕ) (y : ℂ) :
    columnCoord flat_cont (testedImage_cont hq t) i y =
      q y * columnCoord flat_cont (image_slices t).continuous i y := by
  unfold columnCoord kernelColumn
  rw [← real_inner_smul_right,jet_smul]
  have he := funext (testedImage_value q t y)
  congr 2

theorem tested_row_ae (t : ℝ) (i : ℕ) :
    ⇑(kernelRow flat_cont (testedImage_cont hq t) i) =ᵐ[volume]
      fun y => diskProbe q y * kernelRow flat_cont (image_slices t).continuous i y := by
  unfold kernelRow
  filter_upwards [plane_ae _ (columnCoord_cont flat_cont (testedImage_cont hq t) i),
    plane_ae _ (columnCoord_cont flat_cont (image_slices t).continuous i)] with y hy he
  rw [hy,he]
  by_cases h : y ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h,diskProbe,indicator_of_mem (ball_subset_closedBall h),
      tested_coord hq]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

abbrev flatProbe := probeMode flat_cont (q := fun _ => 1) continuousOn_const

def testRows (t : ℝ) (i : ℕ) (_ : ℝ) := kernelRow flat_cont (testedImage_cont hq t) i

def flatRows (t : ℝ) (i : ℕ) (_ : ℝ) := kernelRow flat_cont (image_slices t).continuous i

theorem testRow_le (hK : ∀ y, ‖diskProbe q y‖ ≤ K) (t : ℝ) (i : ℕ) :
    ‖rowError flat (testRows hq t) (probeMode flat_cont hq.continuous.continuousOn) t i‖ ≤
      K * ‖rowError flat (flatRows t) flatProbe t i‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  let a := Real.exp (-t*minMax flat i)
  let b := probeMode flat_cont hq.continuous.continuousOn i
  filter_upwards [Lp.coeFn_sub (testRows hq t i t) (a • b),Lp.coeFn_sub (flatRows t i t)
    (a • flatProbe i),Lp.coeFn_smul a b,Lp.coeFn_smul a (flatProbe i),tested_row_ae hq t i,
    probeMode_ae flat_cont hq.continuous.continuousOn i,
    probeMode_ae flat_cont (q := fun _ => 1) continuousOn_const i] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have he : rowError flat (testRows hq t) (probeMode flat_cont hq.continuous.continuousOn) t i y =
      diskProbe q y * rowError flat (flatRows t) flatProbe t i y := by
    change (testRows hq t i t - a • b) y = diskProbe q y * (flatRows t i t - a • flatProbe i) y
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    unfold b flatProbe testRows flatRows
    rw [h₅,h₆,h₇]
    by_cases h : y ∈ closedBall (0:ℂ) 1
    · simp only [diskProbe,indicator_of_mem h]
      ring
    · simp [diskProbe,indicator_of_notMem h]
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimComparison -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

theorem image_sum_error (hs : s ∈ Ioo (0:ℝ) 1) (S : Finset ℕ) :
    ∑ i ∈ S, ‖rowError flat (flatRows (s^4)) flatProbe (s^4) i‖ ≤ imageConstant/s := by
  have h : ∀ t, 0 < t → heat flat t ≤ (1/4)/t := fun t ht =>
    (flat_heat_upper ht).trans_eq (by ring)
  have hc (i : ℕ) : ContinuousOn (imageRow i) (Ioc 0 s) := fun u hu =>
    (imageRow_derivative ⟨hu.1,hu.2.trans_lt hs.2⟩ i).continuousAt.continuousWithinAt
  have he := quartic_rows flat_cont hs.1
    (by norm_num : (0:ℝ) < 1/4) h image_initial hc (K := 8192 * Real.sqrt π)
    (fun u hu => by
      have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans hs.2⟩
      exact ⟨fun i => imageForce i u,imageRow_derivative ht,imageForce_bound ht⟩) S

  refine he.trans_eq ?_
  have hp := hs.1
  rw [imageConstant,show Real.sqrt (s^3) = s*Real.sqrt s by
    rw [show s^3 = s^2*s by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]]
  field_simp

include hq in
theorem local_image_compare (hs : s ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ K)
    (hK : ∀ y, ‖diskProbe q y‖ ≤ K) :
    |kernelDiagonal (testedImage q) (s^4) - localHeat flat_cont q (s^4)| ≤ K*imageConstant/s := by
  let b := probeMode flat_cont hq.continuous.continuousOn
  let a := testRows hq (s^4)
  have hb (S : Finset ℕ) : ∑ i ∈ S, ‖rowError flat a b (s^4) i‖ ≤ K*imageConstant/s := by
    refine (Finset.sum_le_sum (fun i _ => testRow_le hq hK (s^4) i)).trans ?_
    rw [← Finset.mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (image_sum_error hs S) hk
  have he : Summable (fun i => ‖rowError flat a b (s^4) i‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hb
  have hp := (quartic_time hs).1
  obtain ⟨_,hM⟩ := probeMode_bound flat_cont hq.continuous.continuousOn
  have ha := rows_summable flat_cont hp hM he
  have hi := (rowTrace_error flat_cont he
    (probeMode_total flat_cont hq.continuous.continuousOn hp)).trans
    (le_of_tendsto he.hasSum (Eventually.of_forall hb))
  have hd : rowTrace flat_cont (fun i => a i (s^4)) = kernelDiagonal (testedImage q) (s^4) :=
    kernel_trace_integral flat_cont (testedImage_cont hq (s^4)) ha
  rwa [hd] at hi

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimAsymptotic -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

include hq in
theorem local_image_error (hk : 0 ≤ K) (hK : ∀ y, ‖diskProbe q y‖ ≤ K) (ht : t ∈ Ioo (0:ℝ) 1) :
    |kernelDiagonal (testedImage q) t - localHeat flat_cont q t| ≤ K*imageConstant/Real.sqrt (Real.sqrt t) := by
  have hp := ht.1
  have hh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : Real.sqrt x < 1 := by
    nlinarith [Real.sq_sqrt hx]
  have hs : Real.sqrt (Real.sqrt t) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,hh (by positivity) (hh hp.le ht.2)⟩
  have hi := local_image_compare hq hs hk hK
  rwa [show (Real.sqrt (Real.sqrt t))^4 = t by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]] at hi


include hq in
theorem local_image_bigO :
    (fun t => localHeat flat_cont q t - kernelDiagonal (testedImage q) t) =O[𝓝[>] 0]
      (fun t : ℝ => t^(-(1/4:ℝ))) := by
  obtain ⟨M,hM,h⟩ := probe_bounded hq.continuous.continuousOn
  apply IsBigO.of_bound (M*imageConstant)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hp := ht.1
  rw [Real.norm_eq_abs,abs_sub_comm,Real.rpow_neg hp.le,
    Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,
    show t^(1/4:ℝ) = Real.sqrt (Real.sqrt t) by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      norm_num]
  exact local_image_error hq hM.le h ht


include hq in
theorem local_image_boundary :
    (fun t => kernelDiagonal (testedImage q) t - averageArea q/t -
      (kernelDiagonal flatImage t - (1/4)/t) * boundaryMean q) =O[𝓝[>] 0]
      (fun t : ℝ => t^(-(1/4:ℝ))) := by
  obtain ⟨K,hk,hK⟩ := surface_deviation hq
  apply IsBigO.of_bound (K/2)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  refine (testedImage_difference hq ht.1 hk hK).trans (le_mul_of_one_le_right (by positivity) ?_)
  have hp := ht.1
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp ht.2.le (by norm_num)

def rimTerm (q : ℂ → ℝ) := (-Real.sqrt π / 4) * boundaryMean q

include hq in
theorem local_perimeter_expansion :
    hasExpansion (localHeat flat_cont q) (averageArea q) (rimTerm q) 0 (-(1/4)) := by
  have hi := perimeter_expansion
  unfold hasExpansion at hi ⊢
  have he := ((local_image_bigO hq).add (local_image_boundary hq)).add
    ((hi.sub image_error).const_mul_left (boundaryMean q))
  refine he.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  unfold rimTerm
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimZeta -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

variable {z : ℂ}

include hq in
theorem rim_subtracted :
    remainderEstimate (averageArea q) (rimTerm q) 0 (localHeat flat_cont q) (-(1/4)) := by
  simpa only [Complex.ofReal_zero] using (local_perimeter_expansion hq).estimate

def rimMellin (q : ℂ → ℝ) :=
  _root_.mellin (subtracted (averageArea q) (rimTerm q) 0 (localHeat flat_cont q))

def rimZeta (q : ℂ → ℝ) :=
  regularized (averageArea q) (rimTerm q) 0 (localHeat flat_cont q)

include hq in
theorem rimZeta_analytic (hz : 1/4 < z.re) : AnalyticAt ℂ (rimMellin q) z := by
  have hc := hq.continuous.continuousOn (s := closedBall 0 1)
  obtain ⟨_,_,h⟩ := local_decay flat_cont hc
  exact remainder_analytic _ _ _ (minMax_pos flat_cont 0)
    (fun _ ht => (local_time_diff flat_cont hc ht).continuousAt.continuousWithinAt)
    h (rim_subtracted hq) (by rwa [neg_neg])

include hq in
theorem rimZeta_agrees (hz : 1 < z.re) :
    rimZeta q z = localZeta flat_cont q z :=
  regularized_agrees _ _ _ hz (tested_mellin hq hz)

include hq in
theorem rimZeta_meromorphic :
    MeromorphicOn (rimZeta q) {z : ℂ | 1/4 < z.re} :=
  fun _ hz => regularized_meromorphic _ _ _ (rimZeta_analytic hq hz)


include hq in
theorem rimZeta_regular (hz : 1/4 < z.re) (h : z ≠ 1) (h' : z ≠ 1/2) :
    AnalyticAt ℂ (rimZeta q) z :=
  regularized_analytic _ _ _ (rimZeta_analytic hq hz) h h'

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimResidue -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

def rimAtHalf (q : ℂ → ℝ) (z : ℂ) :=
  ((z-1/2) * (rimMellin q z + (averageArea q : ℂ)/(z-1)) + (rimTerm q : ℂ)) *
    (Complex.Gamma z)⁻¹

include hq in
theorem rimAtHalf_analytic : AnalyticAt ℂ (rimAtHalf q) (1/2) := by
  have h : AnalyticAt ℂ (fun z => (averageArea q : ℂ)/(z-1)) (1/2) :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (by norm_num)
  exact (((analyticAt_id.fun_sub analyticAt_const).fun_mul
    ((rimZeta_analytic hq (by norm_num : 1/4 < ((1/2:ℂ)).re)).fun_add h)).fun_add
    analyticAt_const).fun_mul (reciprocal_analytic _)

theorem rimAtHalf_value (q : ℂ → ℝ) :
    rimAtHalf q (1/2) = -(boundaryMean q : ℂ)/4 := by
  have hp : (↑(Real.sqrt π):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [rimAtHalf,rimTerm,sub_self,zero_mul,zero_add,sqrt_gamma,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  field_simp

theorem rimAtHalf_identity (q : ℂ → ℝ) {z : ℂ} (h : z ≠ 1/2) :
    (z-1/2)*rimZeta q z = rimAtHalf q z := by
  simp only [rimZeta,regularized,finitePart,zero_mul,add_zero,rimAtHalf,rimMellin]
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

include hq in
theorem local_boundary_residue : Tendsto (fun z => (z-1/2)*rimZeta q z)
    (𝓝[≠] (1/2)) (𝓝 (-(boundaryMean q : ℂ)/4)) := by
  rw [← rimAtHalf_value]
  apply (rimAtHalf_analytic hq).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rimAtHalf_identity q hz).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LocalRimOrder -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

open HarmonicMass
variable {T s t K : ℝ}

open scoped Real
open Asymptotics

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)

include hq in
theorem local_boundary_order (h : boundaryMean q ≠ 0) :
    meromorphicOrderAt (rimZeta q) (1/2) = ((-1:ℤ) : WithTop ℤ) := by
  have he : MeromorphicAt (rimZeta q) (1/2) :=
    rimZeta_meromorphic hq _ (by change 1/4 < ((1/2:ℂ)).re; norm_num)
  apply (meromorphicOrderAt_eq_int_iff he).mpr
  refine ⟨rimAtHalf q,rimAtHalf_analytic hq,?_,?_⟩
  · rw [rimAtHalf_value]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h)) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : z ≠ 1/2 := hz
    rw [zpow_neg_one,smul_eq_mul,← rimAtHalf_identity q hp,inv_mul_cancel_left₀ (sub_ne_zero.mpr hp)]

include hq in
theorem local_boundary_regular (h : boundaryMean q = 0) :
    AnalyticAt ℂ (rimZeta q) (1/2) := by
  have he : rimZeta q = fun z =>
      (rimMellin q z + (averageArea q : ℂ)/(z-1)) * (Complex.Gamma z)⁻¹ := by
    funext z
    simp only [rimZeta,rimMellin,regularized,finitePart,rimTerm,h,mul_zero,Complex.ofReal_zero,
      zero_div,add_zero,zero_mul]
  rw [he]
  have ha : AnalyticAt ℂ (fun z => (averageArea q : ℂ)/(z-1)) (1/2) :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (by norm_num)
  exact ((rimZeta_analytic hq (by norm_num : 1/4 < ((1/2:ℂ)).re)).fun_add ha).fun_mul
    (reciprocal_analytic _)

end DiskDet.Sobolev.DirichletHeat

end
end
