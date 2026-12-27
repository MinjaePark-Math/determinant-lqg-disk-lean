import DiskDet.StripFreezeProfile

/-! ## StripFreezeData -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

theorem radial_closed (x : ℂ) : ‖x‖⁻¹ • x ∈ closedBall (0:ℂ) 1 := by
  by_cases he : x = 0
  · simp [he]
  have h := norm_pos_iff.mpr he
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']

include hs in
theorem density_floor :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ closedBall (0:ℂ) 1, 2*d ≤ diskDensity σ x := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) (density_regular hs).continuous.continuousOn
  exact ⟨diskDensity σ z / 2,half_pos (density_positive σ z),
    fun x hx => by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hz hx⟩

def frozenProfile (σ q : ℂ → ℝ) (t : ℝ) (y : ℂ) :=
  surfaceValue (integratedProbe σ q) y *
    stripProfile (surfaceValue (diskDensity σ) y) t (slack y)

def frozenMass (σ q : ℂ → ℝ) (t : ℝ) := ∫ y in D, frozenProfile σ q t y

include hs hq in
theorem frozen_meas (t : ℝ) : Measurable (frozenProfile σ q t) := by
  have ha := surface_meas (integrated_regular hq hs)
  have hc := surface_meas (density_regular hs)
  have hd := slack_smooth.continuous.measurable
  unfold frozenProfile stripProfile
  fun_prop

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripFreezePoint -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

include hs hq
theorem frozen_int (ht : 0 < t) : IntegrableOn (frozenProfile σ q t) D := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (integrated_regular hq hs).continuous.continuousOn
  refine (disk_int (continuous_const (y := B))).mono' (frozen_meas hq hs t).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have he := density_positive σ (‖y‖⁻¹ • y)
  unfold frozenProfile stripProfile surfaceValue
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
    (hB _ (radial_closed y))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem freezing_point (hd : 0 < d) (hl : ∀ x ∈ closedBall (0:ℂ) 1, 2*d ≤ diskDensity σ x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ D,
      ‖integratedProbe σ q x * stripProfile (diskDensity σ x) t (slack x) -
        frozenProfile σ q t x‖ ≤ K * (halfGaussian (t/d) (slack x) * slack x) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (integrated_regular hq hs).continuous.continuousOn
  have hbp := (norm_nonneg _).trans (hB _ (radial_closed 0))
  obtain ⟨A,ha,hA⟩ := surface_deviation (integrated_regular hq hs)
  obtain ⟨F,hf,hF⟩ := surface_deviation (density_regular hs)
  refine ⟨A+B*F/d,by positivity,fun t ht x hx => ?_⟩
  have hc := hl _ (ball_subset_closedBall hx)
  have hv : 2*d ≤ surfaceValue (diskDensity σ) x := hl _ (radial_closed x)
  have hp := (slack_pos hx).le
  have he : 0 ≤ stripProfile d t (slack x) := (Real.exp_pos _).le
  have hi : ‖surfaceValue (integratedProbe σ q) x‖ ≤ B := hB _ (radial_closed x)
  rw [frozenProfile,← strip_half,show ∀ p r g j : ℝ, p*g-r*j = (p-r)*g+r*(g-j)
    from fun _ _ _ _ => by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (hA _ hx) (strip_major ht hc hd _) (norm_nonneg _) (by positivity))
    (mul_le_mul hi ((strip_lipschitz hd ht hc hv _).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hF _ hx) hd.le) he)) (norm_nonneg _) hbp)).trans_eq ?_
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripFreezeIntegral -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

include hs hq
theorem freezing_integral :
    ∃ A : ℝ, ∀ t : ℝ, 0 < t → ‖skinMass σ q t - frozenMass σ q t‖ ≤ A*t := by
  obtain ⟨d,hd,hl⟩ := density_floor hs
  obtain ⟨K,hk,hK⟩ := freezing_point hq hs hd hl
  refine ⟨K * π * (2/d),fun t ht => ?_⟩
  have hi : Continuous (fun y => integratedProbe σ q y *
      stripProfile (diskDensity σ y) t (slack y)) := by
    have hu := (integrated_regular hq hs).continuous
    have hv := (density_regular hs).continuous
    have he := slack_smooth.continuous
    unfold stripProfile
    fun_prop
  have hf : Continuous (halfGaussian (t/d)) := by unfold halfGaussian; fun_prop
  have he := frozen_int hq hs ht
  rw [skinMass,frozenMass,← integral_sub (disk_int hi) he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (rim_loss (div_pos ht hd)) hk).trans_eq (show K*(π*(2*(t/d))) = K*π*(2/d)*t by ring))
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((disk_int hi).sub he).norm
    (disk_int (continuous_const.mul ((hf.comp slack_smooth.continuous).mul slack_smooth.continuous)))
    measurableSet_ball (hK t ht)

theorem freezing_order :
    (fun t => skinMass σ q t - frozenMass σ q t) =O[𝓝[>] 0] (fun t : ℝ => t) := by
  obtain ⟨A,hA⟩ := freezing_integral hq hs
  apply IsBigO.of_bound A
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_of_nonneg (show 0 < t from ht).le]
  exact hA t ht

omit hq hs in
theorem polar_frozen (σ q : ℂ → ℝ) (t : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    frozenProfile σ q t (Complex.polarCoord.symm p) =
      integratedProbe σ q (circleMap 0 1 p.2) *
      halfGaussian (t / diskDensity σ (circleMap 0 1 p.2)) (1-p.1^2) := by
  rw [frozenProfile,surface_polar _ p hp,surface_polar _ p hp,strip_half,
    slack,Complex.norm_polarCoord_symm,abs_of_pos hp]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleBox -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

def radialIntegrand (σ q : ℂ → ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  p.1 * (integratedProbe σ q (circleMap 0 1 p.2) *
    halfGaussian (t / diskDensity σ (circleMap 0 1 p.2)) (1-p.1^2))

theorem frozen_box (σ q : ℂ → ℝ) (t : ℝ) :
    frozenMass σ q t =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, radialIntegrand σ q t p := by
  let S := (Iio (1:ℝ) ×ˢ (univ : Set ℝ))
  have hm : MeasurableSet S := measurableSet_Iio.prod MeasurableSet.univ
  rw [frozenMass,← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
  have he : (Ioi (0:ℝ) ×ˢ Ioo (-π) π) ∩ S = Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π := by
    ext p
    simp [S, and_assoc,and_comm]
  rw [← he,← setIntegral_indicator hm]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hpos : 0 < p.1 := hp.1
  have hw : Complex.polarCoord.symm p ∈ D ↔ p.1 < 1 := by
    rw [D,mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hpos]
  have hv : p ∈ S ↔ p.1 < 1 := by simp [S]
  by_cases h : p.1 < 1
  · simp only [radialIntegrand,indicator_of_mem (hw.mpr h),indicator_of_mem (hv.mpr h),smul_eq_mul,
      polar_frozen _ _ _ _ hpos]
  · simp only [indicator_of_notMem (mt hw.mp h),indicator_of_notMem (mt hv.mp h),smul_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleFubini -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

include hs hq
theorem radialIntegrand_cont (t : ℝ) : Continuous (radialIntegrand σ q t) := by
  have hc := (integrated_regular hq hs).continuous
  have hd := (density_regular hs).continuous
  have hu : Continuous (circleMap 0 1) := by fun_prop
  unfold radialIntegrand
  simp_rw [← strip_half]
  unfold stripProfile
  fun_prop

theorem radial_integrable (t : ℝ) : Integrable (radialIntegrand σ q t)
    ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
  rw [Measure.prod_restrict]
  exact ((radialIntegrand_cont hq hs t).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem radial_fubini (t : ℝ) :
    frozenMass σ q t = ∫ θ in Ioo (-π) π, ∫ r in Ioo (0:ℝ) 1,
      radialIntegrand σ q t (r,θ) := by
  rw [frozen_box,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ (radial_integrable hq hs t)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleGaussian -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

theorem strip_gaussian (ht : 0 < t) :
    (∫ r in Ioo (0:ℝ) 1, r * halfGaussian t (1-r^2)) =
      (Real.sqrt π * Real.sqrt t - imageTail t)/2 := by
  have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
  have he := slack_polar (halfGaussian t)
  rw [slack_integral hc,halfGaussian_truncated ht] at he
  apply mul_right_cancel₀ Real.pi_pos.ne'
  linarith

def edgeProbe (σ q : ℂ → ℝ) (z : ℂ) := q z * metricRoot σ z

theorem density_square (σ : ℂ → ℝ) (z : ℂ) : diskDensity σ z = metricRoot σ z ^ 2 := by
  rw [diskDensity,metricRoot,two_mul,Real.exp_add,sq]

theorem edge_identity (σ q : ℂ → ℝ) (t : ℝ) (z : ℂ) :
    integratedProbe σ q z * (Real.sqrt π * Real.sqrt (t/diskDensity σ z) - 
      imageTail (t/diskDensity σ z))/2 =
    (Real.sqrt π * Real.sqrt t/2)*edgeProbe σ q z -
      integratedProbe σ q z/2 * imageTail (t/diskDensity σ z) := by
  have hp := metricRoot_pos σ z
  rw [Real.sqrt_div' _ (density_positive σ z).le,integratedProbe,edgeProbe,density_square,
    Real.sqrt_sq hp.le]
  field_simp

def radialMass (σ q : ℂ → ℝ) (t θ : ℝ) :=
  ∫ r in Ioo (0:ℝ) 1, radialIntegrand σ q t (r,θ)

theorem radial_value (σ q : ℂ → ℝ) (ht : 0 < t) (θ : ℝ) :
    radialMass σ q t θ =
    (Real.sqrt π * Real.sqrt t/2)*edgeProbe σ q (circleMap 0 1 θ) -
      integratedProbe σ q (circleMap 0 1 θ)/2 *
        imageTail (t/diskDensity σ (circleMap 0 1 θ)) := by
  rw [← edge_identity,radialMass,mul_div_assoc,← strip_gaussian (div_pos ht (density_positive σ _)),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  exact mul_left_comm _ _ _

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleTail -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

theorem scaled_tail (hd : 0 < d) (ha : d ≤ a) (ht : t ∈ Ioo (0:ℝ) 1) :
    imageTail (t/a) ≤ (8*(1/d)*(Real.sqrt π*Real.sqrt (2*(1/d))))*t := by
  have hp := ht.1
  have hv := hd.trans_le ha
  have he : t/a ≤ 1/d := by gcongr; exact ht.2.le
  refine (imageTail_le (div_pos hp hv)).trans ?_
  calc
    _ ≤ 8*(t/d)*(Real.sqrt π*Real.sqrt (2*(1/d))) := by gcongr
    _ = _ := by ring

include hq hs
theorem radial_uniform :
    ∃ C : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, ∀ θ : ℝ,
      ‖radialMass σ q t θ - (Real.sqrt π * Real.sqrt t/2)*edgeProbe σ q (circleMap 0 1 θ)‖ ≤
      C*t := by
  obtain ⟨d,hd,hl⟩ := density_floor hs
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (integrated_regular hq hs).continuous.continuousOn
  have hk := (norm_nonneg _).trans (hB _ (radial_closed 0))
  refine ⟨B/2*(8*(1/d)*(Real.sqrt π*Real.sqrt (2*(1/d)))),fun t ht θ => ?_⟩
  have hc : circleMap 0 1 θ ∈ closedBall (0:ℂ) 1 := by simp [norm_circleMap_zero]
  have ha : d ≤ diskDensity σ (circleMap 0 1 θ) := by linarith [hl _ hc]
  rw [radial_value σ q ht.1,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,
    norm_div,Real.norm_of_nonneg (imageTail_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_assoc (B/2)]
  exact mul_le_mul (div_le_div_of_nonneg_right (hB _ hc) (by norm_num)) (scaled_tail hd ha ht)
    (imageTail_nonneg _) (by positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleMass -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

def skinCoefficient (σ q : ℂ → ℝ) := π * Real.sqrt π * boundaryMean (edgeProbe σ q)

include hq hs
theorem edge_continuous : Continuous (edgeProbe σ q) :=
  hq.continuous.mul (metricRoot_smooth hs).continuous

theorem frozen_estimate : ∃ A : ℝ, ∀ t ∈ Ioo (0:ℝ) 1,
    ‖frozenMass σ q t - skinCoefficient σ q * Real.sqrt t‖ ≤ A*t := by
  obtain ⟨C,hC⟩ := radial_uniform hq hs
  refine ⟨C*(2*π),fun t ht => ?_⟩
  let g := fun θ => (Real.sqrt π * Real.sqrt t / 2)*edgeProbe σ q (circleMap 0 1 θ)
  have hg : Continuous g :=
    continuous_const.mul ((edge_continuous hq hs).comp (by fun_prop))
  have hi : IntegrableOn g (Ioo (-π) π) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hr : IntegrableOn (radialMass σ q t) (Ioo (-π) π) :=
    (radial_integrable hq hs t).integral_prod_right
  have he : (∫ θ in Ioo (-π) π, g θ) = skinCoefficient σ q * Real.sqrt t := by
    unfold g skinCoefficient
    rw [integral_const_mul,surface_angle]
    ring
  rw [← he,radial_fubini hq hs]
  change ‖(∫ θ in Ioo (-π) π, radialMass σ q t θ) - ∫ θ in Ioo (-π) π, g θ‖ ≤ _
  rw [← integral_sub hr hi]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top)
    (fun θ _ => hC t ht θ)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleError -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

include hq hs
theorem skin_estimate : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioo (0:ℝ) 1,
    ‖skinMass σ q t - skinCoefficient σ q * Real.sqrt t‖ ≤ A*t := by
  obtain ⟨B,hB⟩ := freezing_integral hq hs
  obtain ⟨C,hC⟩ := frozen_estimate hq hs
  refine ⟨|B+C|,abs_nonneg _,fun t ht => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (frozenMass σ q t) _).trans ?_
  exact (add_le_add (hB t ht.1) (hC t ht)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le)

theorem skin_error :
    (fun t => (skinMass σ q t - skinCoefficient σ q * Real.sqrt t)/(4*π*t))
      =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/4:ℝ))) := by
  obtain ⟨A,hA,he⟩ := skin_estimate hq hs
  apply IsBigO.of_bound (A/(4*π))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hp := ht.1
  rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*t)]
  refine le_trans (b := A/(4*π)) ?_ (le_mul_of_one_le_right (by positivity) ?_)
  · exact (div_le_div_of_nonneg_right (he t ht) (by positivity : 0 ≤ 4*π*t)).trans_eq
      (by field_simp)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp ht.2.le (by norm_num)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAnglePerimeter -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

def leadingLength (σ : ℂ → ℝ) := -diskLength σ/(8*Real.sqrt π)

theorem skin_identity (σ q : ℂ → ℝ) (ht : 0 < t) :
    skinCoefficient σ q * Real.sqrt t / (4*π*t) =
      -(rimTerm (edgeProbe σ q) / Real.sqrt t) := by
  unfold skinCoefficient rimTerm
  field_simp
  rw [Real.sq_sqrt ht.le]

theorem leadingLength_identity (σ : ℂ → ℝ) :
    leadingLength σ = rimTerm (edgeProbe σ (fun _ => 1)) := by
  have he : edgeProbe σ (fun _ => 1) = fun z => Real.exp (σ z) := by
    funext z
    simp only [edgeProbe,metricRoot,one_mul]
  rw [leadingLength,rimTerm,he,diskLength]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

include hq hs in
theorem conformal_local_perimeter :
    hasExpansion (localHeat hs.continuous.continuousOn q)
      (averageArea (integratedProbe σ q)) (rimTerm (edgeProbe σ q)) 0 (-(1/4)) := by
  unfold hasExpansion
  refine ((optical_local_formula hq hs).sub (skin_error hq hs)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [sub_div (skinMass _ _ _),skin_identity _ _ (show 0 < t from ht)]
  ring

include hs in
theorem conformal_perimeter :
    hasExpansion (heat σ) (leadingArea σ) (leadingLength σ) 0 (-(1/4)) := by
  rw [leadingLength_identity]
  unfold hasExpansion
  refine ((optical_heat_formula hs).sub (skin_error (q := fun _ => 1) contDiff_const hs)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [sub_div (skinMass _ _ _),skin_identity _ _ (show 0 < t from ht)]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripAngleLimit -/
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

variable {w q σ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q)
variable (hp : ∀ x ∈ closedBall (0:ℂ) 1, 0 < w x)
variable {x y z : ℂ} {b : ℝ}

variable {M : ℝ}

variable {a c d u v : ℝ} (hs : ContDiff ℝ ∞ σ)

theorem perimeter_extract {F : ℝ → ℝ} (h : hasExpansion F a b 0 (-(1/4))) :
    Tendsto (fun t : ℝ => Real.sqrt t * (F t - a/t)) (𝓝[>] 0) (𝓝 b) := by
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

include hs in
theorem conformal_perimeter_limit :
    Tendsto (fun t : ℝ => Real.sqrt t * (heat σ t - leadingArea σ/t))
      (𝓝[>] 0) (𝓝 (-diskLength σ/(8*Real.sqrt π))) :=
  perimeter_extract (conformal_perimeter hs)

include hs hq in
theorem conformal_local_perimeter_limit :
    Tendsto (fun t : ℝ => Real.sqrt t *
      (localHeat hs.continuous.continuousOn q t - averageArea (integratedProbe σ q)/t))
      (𝓝[>] 0) (𝓝 (rimTerm (edgeProbe σ q))) :=
  perimeter_extract (conformal_local_perimeter hq hs)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LengthPathPowers -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}


theorem perimeter_power (ht : 0 < t) :
    1 / (Real.sqrt t * t) = t^(-3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,show (-3/2:ℝ) = -(1/2+1) by norm_num,Real.rpow_neg ht.le,
    Real.rpow_add ht,Real.rpow_one,one_div]

theorem perimeter_factor (ht : 0 < t) :
    t^(-(1/4:ℝ))/t = t^(-5/4:ℝ) := by
  rw [show (-5/4:ℝ) = -(1/4) - 1 by norm_num,Real.rpow_sub ht,Real.rpow_one]

theorem perimeter_divide (x a b : ℝ) (ht : 0 < t) :
    (x - (a/t + b/Real.sqrt t + 0))/t =
      x/t - (a*t^(-2:ℝ) + b*t^(-3/2:ℝ)) := by
  have he : t^(-2:ℝ) = (t^2)⁻¹ := by rw [Real.rpow_neg ht.le]; norm_cast
  rw [← perimeter_power ht,he]
  ring

theorem perimeter_tail_power {d : ℝ} (hd : 0 < d) (ht : d ≤ t) :
    t^(-3/2:ℝ) ≤ d^(-(1/4:ℝ))*t^(-5/4:ℝ) := by
  have hp := hd.trans_le ht
  rw [show (-3/2:ℝ) = -(1/4)+(-5/4) by norm_num,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd ht (by norm_num))
    (by positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LengthPathPoint -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}


include hs
theorem length_integrand_small :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ ∀ t ∈ Ioo (0:ℝ) d,
      ‖heat σ t/t - (leadingArea σ*t^(-2:ℝ) + leadingLength σ*t^(-3/2:ℝ))‖ ≤
        K*t^(-5/4:ℝ) := by
  have h := conformal_perimeter hs
  unfold hasExpansion at h
  obtain ⟨K,hK,hk⟩ := h.exists_pos
  obtain ⟨d,hd,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hk.bound
  refine ⟨K,d,hK,hd,fun t ht => ?_⟩
  have hp := ht.1
  have hu : ‖heat σ t - (leadingArea σ/t + leadingLength σ/Real.sqrt t + 0)‖ ≤
      K*‖t^(-(1/4:ℝ))‖ := he ht
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ t^(-(1/4:ℝ)))] at hu
  rw [← perimeter_divide _ _ _ hp,norm_div,Real.norm_of_nonneg hp.le,← perimeter_factor hp,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hu hp.le

theorem length_integrand :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      ‖heat σ t/t - (leadingArea σ*t^(-2:ℝ) + leadingLength σ*t^(-3/2:ℝ))‖ ≤
        K*t^(-5/4:ℝ) := by
  obtain ⟨K,d,hK,hd,he⟩ := length_integrand_small hs
  obtain ⟨B,hB,h⟩ := leading_integrand hs
  let L := (B+‖leadingLength σ‖)*d^(-(1/4:ℝ))
  refine ⟨max K L,hK.le.trans (le_max_left _ _),fun t ht => ?_⟩
  rcases lt_or_ge t d with htd|htd
  · exact (he t ⟨ht,htd⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ t^(-3/2:ℝ))]
  refine (add_le_add (h t ht) le_rfl).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (perimeter_tail_power hd htd)
    (by positivity : 0 ≤ B+‖leadingLength σ‖)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LengthPathCutoff -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}


theorem quartic_integral (K : ℝ) (hε : 0 < ε) :
    (∫ t in Ioi ε, K*t^(-5/4:ℝ)) = 4*K*ε^(-(1/4:ℝ)) := by
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1) hε,
    show (-5/4:ℝ) + 1 = -(1/4) by norm_num]
  ring

theorem length_integral (K : ℝ) (hε : 0 < ε) :
    (∫ t in Ioi ε, K*t^(-3/2:ℝ)) = 2*K/Real.sqrt ε := by
  rw [error_integral K hε,Real.rpow_neg hε.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]

include hs in
theorem length_cutoff :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      |cutoffLog σ ε + (leadingArea σ/ε + 2*leadingLength σ/Real.sqrt ε)| ≤
        K*ε^(-(1/4:ℝ)) := by
  obtain ⟨K,hK,h⟩ := length_integrand hs
  refine ⟨4*K,by positivity,fun ε hε => ?_⟩
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1) hε
  have hj := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε
  have hl := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) hε
  have he := norm_integral_le_of_norm_le
    (f := fun t => heat σ t / t - (leadingArea σ * t ^ (-2:ℝ) + leadingLength σ*t^(-3/2:ℝ)))
    (hi.const_mul K) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t (hε.trans ht))
  have ha := hj.const_mul (leadingArea σ)
  have hb := hl.const_mul (leadingLength σ)
  have hab : Integrable (fun x : ℝ => leadingArea σ*x^(-2:ℝ) + leadingLength σ*x^(-3/2:ℝ))
      (volume.restrict (Ioi ε)) := ha.add hb
  rw [integral_sub (integral_log_time hs.continuous.continuousOn hε) hab,
    integral_add ha hb,leading_integral _ hε,length_integral _ hε,quartic_integral _ hε,
    Real.norm_eq_abs] at he
  rw [cutoffLog,neg_add_eq_sub,abs_sub_comm]
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LengthPathDifference -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}


def pathLength (σ q : ℂ → ℝ) := leadingLength (line σ q 1) - leadingLength σ

theorem path_length_disk (q : ℂ → ℝ) : pathLength flat q = lengthChange q := by
  have he : diskLength flat = 2*Real.pi := by
    simp [diskLength,flat,boundaryMean,Real.circleAverage_const]
  rw [pathLength,leadingLength,leadingLength,he,
    show line flat q 1 = q by funext z; simp [line,flat],lengthChange]
  ring

theorem perimeter_path_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      |averageHeat hs.continuous.continuousOn hq.continuous.continuousOn ε -
        (pathArea σ q / ε + pathLength σ q / Real.sqrt ε)| ≤ K*ε^(-(1/4:ℝ)) := by
  have ht : ContDiff ℝ ∞ (line σ q 1) := hs.add (contDiff_const.mul hq)
  obtain ⟨A,hA,h⟩ := length_cutoff hs
  obtain ⟨B,hB,h'⟩ := length_cutoff ht
  refine ⟨(A+B)/2,by positivity,fun ε hε => ?_⟩
  rcases abs_le.mp (h ε hε) with ⟨ha,hb⟩
  rcases abs_le.mp (h' ε hε) with ⟨hc,hd⟩
  have he := cutoff_formula hs.continuous.continuousOn hq.continuous.continuousOn hε
  rw [pathArea,pathLength,div_right_comm,sub_div,sub_div,sub_div]
  simp only [mul_div_assoc (2:ℝ)] at ha hb hc hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## LengthPathAverage -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {t s : ℝ}

open Asymptotics
variable {ε : ℝ}


theorem perimeter_path_expansion :
    hasExpansion (averageHeat hs.continuous.continuousOn hq.continuous.continuousOn)
      (pathArea σ q) (pathLength σ q) 0 (-(1/4)) := by
  obtain ⟨K,_,h⟩ := perimeter_path_bound hs hq
  apply IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [add_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  exact h _ hp

theorem perimeter_disk_expansion :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) 0 (-(1/4)) := by
  rw [← path_area_disk,← path_length_disk]
  exact perimeter_path_expansion (σ := flat) contDiff_const hq

theorem perimeter_disk_limit :
    Tendsto (fun t : ℝ => Real.sqrt t *
      (diskAverage hq.continuous.continuousOn t - areaChange q/t)) (𝓝[>] 0) (𝓝 (lengthChange q)) :=
  perimeter_extract (perimeter_disk_expansion hq)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticPairBarrier -/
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

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {T : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {r : ℕ → ℝ → Plain} {v : ℕ → Plain}

theorem time_barrier {f : ℝ → ℝ} {B : ℝ} (ht : 0 < t)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 B)) (hc : ContinuousOn f (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ d ≤ K) :
    f t - B ≤ t*K := by
  let g := fun s => f s - s*K
  have h (s : ℝ) (hs : s ∈ interior (Ioc 0 t)) :
      ∃ d, HasDerivAt g d s ∧ d ≤ 0 := by
    rw [interior_Ioc] at hs
    obtain ⟨d,hf,h⟩ := hd s hs
    exact ⟨_,hf.sub ((hasDerivAt_id' s).mul_const K),by simpa using sub_nonpos.mpr h⟩
  have hg : AntitoneOn g (Ioc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (hc.sub (continuousOn_id.mul continuousOn_const)) ?_ ?_
    · intro s hs
      obtain ⟨_,he,_⟩ := h s hs
      exact he.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_,he,hb⟩ := h s hs
      rwa [he.deriv]
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 B) := by
    have he : Continuous (fun s : ℝ => s*K) := by fun_prop
    simpa [g] using hb.sub (he.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have he : g t ≤ B := by
    apply ge_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs he
    exact hg ⟨hs,he.le⟩ ⟨ht,le_rfl⟩ he.le
  unfold g at he
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end
