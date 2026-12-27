import DiskDet.OpticalPathFault

/-! ## OpticalPathMeasure -/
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

theorem parametric_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {f : α → β → ℝ} (h : Measurable (Function.uncurry f)) :
    Measurable (fun i => ∫ x, f i x ∂μ) :=
  h.stronglyMeasurable.integral_prod_right.measurable

include hq hσ
theorem correction_meas (t : ℝ) :
    Measurable (fun r => firstCorrection (line σ q r) q t) := by
  unfold firstCorrection correctionIntegrand kernelPair
  apply parametric_integral
  unfold Function.uncurry
  apply parametric_integral
  unfold Function.uncurry
  apply parametric_integral
  unfold Function.uncurry
  have hr : Measurable (fun p : ((ℝ × ℝ) × ℂ) × ℂ => p.1.1.1) := measurable_fst.fst.fst
  have hs : Measurable (fun p : ((ℝ × ℝ) × ℂ) × ℂ => p.1.1.2) := measurable_fst.fst.snd
  exact (optical_meas (optical_path hq hσ) hr (measurable_const.sub hs)
    measurable_fst.snd measurable_snd).mul
      (imageFault_meas hq hσ hr hs measurable_fst.snd measurable_snd)

theorem image_meas (t : ℝ) :
    Measurable (fun r => explicitImage (line σ q r) q t) := by
  refine Measurable.sub ?_ (correction_meas hq hσ t)
  unfold kernelDiagonal
  apply parametric_integral
  unfold Function.uncurry diskImage inverseWidth imageFactor line slack
  have hc := hq.continuous
  have hd := hσ.continuous
  apply Continuous.measurable
  fun_prop

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathInterval -/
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

local notation "Hs" => hσ.continuous.continuousOn
local notation "Hq" => hq.continuous.continuousOn
include hq hσ

theorem line_local_integrable (ht : 0 < t) :
    IntervalIntegrable (fun r => localHeat (line_cont Hs Hq r) q t) volume 0 1 := by
  have h := (average_integrable Hs Hq ht).const_mul (-(1/2:ℝ))
  simpa only [← mul_assoc,show (-(1/2:ℝ)) * -2 = 1 by norm_num,one_mul] using h

theorem image_interval (ht : t ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun r => explicitImage (line σ q r) q t) volume 0 1 := by
  obtain ⟨C,hC⟩ := explicit_uniform hq hσ
  obtain ⟨M,hM,hb⟩ := probe_bounded Hq
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi : IntegrableOn (fun _ : ℝ => M * heat (shift σ M) t + C * Real.sqrt t)
      (Ioc 0 1) volume := integrableOn_const (by simp)
  apply hi.mono' (image_meas hq hσ t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  have e := hC t ht r (Ioc_subset_Icc_self hr)
  have g := probe_uniform Hs Hq hM hb ht.1 (Ioc_subset_Icc_self hr)
  rw [norm_sub_rev] at e
  exact le_trans (norm_le_norm_add_norm_sub' _ _) (add_le_add g e)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathAverage -/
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

local notation "Hs" => hσ.continuous.continuousOn
local notation "Hq" => hq.continuous.continuousOn

def pathImage (σ q : ℂ → ℝ) (t : ℝ) :=
  ∫ r in (0:ℝ)..1, explicitImage (line σ q r) q t

include hq hσ

theorem path_explicit_error :
    (fun t => averageHeat Hs Hq t - pathImage σ q t) =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  obtain ⟨C,hC⟩ := explicit_uniform hq hσ
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [averageHeat,pathImage,← intervalIntegral.integral_sub (line_local_integrable hq hσ ht.1)
    (image_interval hq hσ ht),← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*Real.sqrt t) ?_).trans_eq
    (by norm_num)
  intro r hr
  rw [uIoc_of_le zero_le_one] at hr
  exact hC t ht r (Ioc_subset_Icc_self hr)

theorem path_expansion_iff (a b c : ℝ) :
    hasExpansion (averageHeat Hs Hq) a b c (1/2) ↔
      hasExpansion (pathImage σ q) a b c (1/2) := by
  unfold hasExpansion
  constructor
  · intro he
    exact (he.sub (path_explicit_error hq hσ)).congr' (Eventually.of_forall fun t => by ring)
      EventuallyEq.rfl
  · intro he
    exact (he.add (path_explicit_error hq hσ)).congr' (Eventually.of_forall fun t => by ring)
      EventuallyEq.rfl

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalPathReduction -/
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

include hq
theorem disk_image_iff :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2) ↔
    hasExpansion (pathImage flat q) (areaChange q) (lengthChange q) (constantTerm q) (1/2) :=
  path_expansion_iff hq (σ := flat) contDiff_const _ _ _

theorem ratio_from_image (hr : hasExpansion (pathImage flat q)
    (areaChange q) (lengthChange q) (constantTerm q) (1/2)) (R : ℝ) :
    IsRelativeDeterminant q R ↔
      0 < R ∧ Real.log R = -dirichlet q / 6 - boundaryMean q / 3 :=
  path_spectral_ratio hq.continuous.continuousOn ((disk_image_iff hq).mpr hr) R

theorem determinant_from_image (hr : hasExpansion (pathImage flat q)
    (areaChange q) (lengthChange q) (constantTerm q) (1/2)) :
    IsRelativeDeterminant q (energyDet q) :=
  spectral_energy hq.continuous.continuousOn flat_determinant (by norm_num)
    ((disk_image_iff hq).mpr hr)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetTaylor -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

theorem radius_taylor (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (p x) x) (hm : 0 ≤ M)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖p x‖ ≤ M) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖f r - f 1 - (r-1)*g 1‖ ≤ M*(1-r)^2 := by
  have ha : ∀ x ∈ Ico r 1, ‖g x - g 1‖ ≤ M*(1-r) := by
    intro x hx
    rw [norm_sub_rev]
    refine (norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := 1)
      (fun z _ => (hg z).hasDerivWithinAt)
      (fun z hz => hb z ⟨hr.1.trans (hx.1.trans hz.1),hz.2.le⟩)
      1 (right_mem_Icc.mpr hx.2.le)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hm
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := r) (b := 1)
    (fun z _ => ((hf z).sub ((hasDerivAt_id' z).mul_const (g 1))).hasDerivWithinAt)
    (fun z hz => by simpa only [one_mul] using ha z hz) 1 (right_mem_Icc.mpr hr.2)
  rw [show f r - f 1 - (r-1)*g 1 = (f r - r*g 1) - (f 1 - 1*g 1) by ring,
    norm_sub_rev,sq,← mul_assoc]
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetSlack -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

theorem radius_slack (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (p x) x) (hm : 0 ≤ M)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, ‖p x‖ ≤ M) (hc : ‖g 1‖ ≤ M)
    (hr : r ∈ Icc (0:ℝ) 1) :
    ‖f r - (f 1 - (1-r^2)/2*g 1)‖ ≤ 2*M*(1-r^2)^2 := by
  have h := radius_taylor hf hg hm hb hr
  have he : (1-r)^2 ≤ (1-r^2)^2 := by
    have hs := hr.2
    exact pow_le_pow_left₀ (by linarith) (by nlinarith [hr.1]) 2
  rw [show f r - (f 1 - (1-r^2)/2*g 1) =
    (f r - f 1 - (r-1)*g 1) - (1-r)^2/2*g 1 by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1-r)^2/2)]
  nlinarith [mul_le_mul_of_nonneg_left he hm,
    mul_le_mul_of_nonneg_left hc (sq_nonneg (1-r)),mul_nonneg hm (sq_nonneg (1-r))]

def radiusKernel (g p : ℝ → ℝ) (v r : ℝ) := g r * Real.exp (-v*p r)

def radiusFirst (g p : ℝ → ℝ) (v r : ℝ) :=
  (deriv g r - v*(g r * deriv p r))*Real.exp (-v*p r)

def radiusSecond (g p : ℝ → ℝ) (v r : ℝ) :=
  (deriv (deriv g) r - v*(2 * deriv g r * deriv p r + g r * deriv (deriv p) r) +
    v^2*(g r * deriv p r ^ 2))*Real.exp (-v*p r)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetDeriv -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p)

include hg hp
theorem radius_first (v r : ℝ) : HasDerivAt (radiusKernel g p v) (radiusFirst g p v r) r := by
  have e := (hg.differentiable (by simp) r).hasDerivAt
  have h := (hp.differentiable (by simp) r).hasDerivAt
  convert e.mul (h.const_mul (-v)).exp using 1
  unfold radiusFirst
  ring

theorem radius_second (v r : ℝ) : HasDerivAt (radiusFirst g p v) (radiusSecond g p v r) r := by
  have e := (hg.differentiable (by simp) r).hasDerivAt
  have h := (hp.differentiable (by simp) r).hasDerivAt
  have e' := ((hg.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  have h' := ((hp.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  convert (e'.sub ((e.mul h').const_mul v)).mul (h.const_mul (-v)).exp using 1
  simp only [radiusSecond,Pi.sub_apply,Pi.mul_apply]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetControl -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

def radiusCost (M d : ℝ) := M*(1+1/d)^2*16

theorem radius_polynomial {a b c : ℝ} (hv : 0 ≤ v) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) : |a-v*b+v^2*c| ≤ M*(1+v)^2 := by
  have hm := (abs_nonneg _).trans ha
  refine (abs_add_le _ _).trans ?_
  refine le_trans (b := |a| + |v*b| + |v^2*c|) (add_le_add (abs_sub _ _) le_rfl) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (sq_nonneg v)]
  nlinarith only [ha,mul_le_mul_of_nonneg_left hb hv,
    mul_le_mul_of_nonneg_left hc (sq_nonneg v),mul_nonneg hm hv]

theorem radius_absorb (hd : 0 < d) (hm : 0 ≤ M) (ha : d ≤ a) (hv : 0 ≤ v) :
    M*(1+v)^2*Real.exp (-v*a) ≤ radiusCost M d * Real.exp (-(d*v/2)) := by
  have h : 1+v ≤ (1+1/d)*(1+d*v) := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg d) hv]
  have e := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at e
  have hh := e.trans (mul_le_mul_of_nonneg_left (flux_polynomial (mul_nonneg hd.le hv))
    (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hm)
    (Real.exp_pos _).le).trans ?_
  rw [show M*((1+1/d)^2*(16*Real.exp (d*v/2))) =
      radiusCost M d*Real.exp (d*v/2) by unfold radiusCost; ring,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
    (by unfold radiusCost;positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetBounds -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p)

structure RadiusBounds (g p : ℝ → ℝ) (M d : ℝ) : Prop where
  positive : 0 < d
  nonneg : 0 ≤ M
  low : ∀ r ∈ Icc (0:ℝ) 1, d ≤ p r
  first : |deriv g 1| ≤ M
  tilt : |g 1*deriv p 1| ≤ M
  second : ∀ r ∈ Icc (0:ℝ) 1, |deriv (deriv g) r| ≤ M
  mixed : ∀ r ∈ Icc (0:ℝ) 1, |2 * deriv g r * deriv p r + g r * deriv (deriv p) r| ≤ M
  square : ∀ r ∈ Icc (0:ℝ) 1, |g r * deriv p r ^ 2| ≤ M

variable (h : RadiusBounds g p M d)
include h

theorem radius_first_bound (hv : 0 ≤ v) :
    ‖radiusFirst g p v 1‖ ≤ radiusCost M d * Real.exp (-(d*v/2)) := by
  have hb := radius_polynomial hv h.first h.tilt (c := 0) (by simpa using h.nonneg)
  rw [mul_zero,add_zero] at hb
  rw [radiusFirst,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
    (radius_absorb h.positive h.nonneg (h.low 1 (right_mem_Icc.mpr zero_le_one)) hv)

theorem radius_second_bound (hv : 0 ≤ v) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖radiusSecond g p v r‖ ≤ radiusCost M d * Real.exp (-(d*v/2)) := by
  have hb := radius_polynomial hv (h.second r hr) (h.mixed r hr) (h.square r hr)
  rw [radiusSecond,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
    (radius_absorb h.positive h.nonneg (h.low r hr) hv)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetProfile -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p)

variable (h : RadiusBounds g p M d)


def radiusProfile (g p : ℝ → ℝ) (t u : ℝ) :=
  radiusKernel g p (u^2/(4*t)) 1 - u/2 * radiusFirst g p (u^2/(4*t)) 1

def wallScale (d t : ℝ) := 2*t/d

theorem radius_profile_cont (g p : ℝ → ℝ) (t : ℝ) : Continuous (radiusProfile g p t) := by
  unfold radiusProfile radiusKernel radiusFirst
  fun_prop

theorem radius_cost_nonneg (hm : 0 ≤ M) (d : ℝ) : 0 ≤ radiusCost M d := by
  unfold radiusCost
  positivity

include hg hp h in
theorem radius_approx (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖radiusKernel g p ((1-r^2)^2/(4*t)) r - radiusProfile g p t (1-r^2)‖ ≤
      2*radiusCost M d * ((1-r^2)^2 * halfGaussian (wallScale d t) (1-r^2)) := by
  have hv : 0 ≤ (1-r^2)^2/(4*t) := by positivity
  have hm := radius_cost_nonneg h.nonneg d
  refine (radius_slack (radius_first hg hp _) (radius_second hg hp _) (by positivity)
    (fun _ hx => radius_second_bound h hv hx) (radius_first_bound h hv) hr).trans_eq ?_
  have hd := h.positive
  unfold halfGaussian wallScale
  rw [show -(d*((1-r^2)^2/(4*t))/2) = -(1/(4*(2*t/d)))*(1-r^2)^2 by field_simp]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetMajorant -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p)

variable (h : RadiusBounds g p M d)


theorem halfGaussian_moment (ht : 0 < t) (u : ℝ) :
    u^2 * halfGaussian t u ≤ 8*t * halfGaussian (2*t) u := by
  let v := 1/(8*t)*u^2
  have he : u^2 ≤ 8*t * Real.exp v := by
    have h : u^2 = 8*t * v := by unfold v;field_simp
    exact h.trans_le (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp v)) (by positivity))
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ halfGaussian t u from (Real.exp_pos _).le)).trans_eq ?_
  rw [halfGaussian,halfGaussian,mul_assoc,← Real.exp_add]
  unfold v
  congr 2
  ring

def radiusSample (g p : ℝ → ℝ) (t r : ℝ) := r * radiusKernel g p ((1-r^2)^2/(4*t)) r

def radiusApprox (g p : ℝ → ℝ) (t r : ℝ) := r * radiusProfile g p t (1-r^2)

include hg hp h in
theorem radius_majorant (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖radiusSample g p t r - radiusApprox g p t r‖ ≤
      2*radiusCost M d * (8*wallScale d t) * (r*halfGaussian (2*wallScale d t) (1-r^2)) := by
  have hm := radius_cost_nonneg h.nonneg d
  have ha := div_pos (mul_pos two_pos ht) h.positive
  rw [radiusSample,radiusApprox,← mul_sub,norm_mul,Real.norm_of_nonneg hr.1]
  refine (mul_le_mul_of_nonneg_left ((radius_approx hg hp h ht hr).trans
    (mul_le_mul_of_nonneg_left (halfGaussian_moment ha _) (by positivity))) hr.1).trans_eq ?_
  unfold wallScale
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusJetIntegral -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ p)

variable (h : RadiusBounds g p M d)


theorem radius_int {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo 0 1) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem approx_int (g p : ℝ → ℝ) (t : ℝ) : IntegrableOn (radiusApprox g p t) (Ioo 0 1) :=
  radius_int (continuous_id.mul ((radius_profile_cont g p t).comp (by fun_prop)))

include hg hp in
theorem sample_cont (t : ℝ) : Continuous (radiusSample g p t) := by
  have h₁ := hg.continuous
  have h₂ := hp.continuous
  unfold radiusSample radiusKernel
  fun_prop

include hg hp h in
theorem radius_remainder (ht : 0 < t) :
    ‖(∫ r in Ioo 0 1, radiusSample g p t r) - ∫ r in Ioo 0 1, radiusApprox g p t r‖ ≤
      2*radiusCost M d * (8*wallScale d t) * (Real.sqrt π * Real.sqrt (2*wallScale d t)/2) := by
  have hm := radius_cost_nonneg h.nonneg d
  have ha : 0 < wallScale d t := div_pos (mul_pos two_pos ht) h.positive
  rw [← integral_sub (radius_int (sample_cont hg hp t)) (approx_int _ _ _)]
  let A := 2*radiusCost M d * (8*wallScale d t)
  have hi : IntegrableOn (fun r => A * (r*halfGaussian (2*wallScale d t) (1-r^2)))
      (Ioo 0 1) := radius_int (by unfold halfGaussian;fun_prop)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  swap
  · rw [integral_const_mul, strip_gaussian (by positivity)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_self _ (imageTail_nonneg _)) (by norm_num)) (by unfold A;positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact radius_majorant hg hp h ht (Ioo_subset_Icc_self hr)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermPrimitive -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c e : ℝ}

def radiusPrimitive (a b c t u : ℝ) :=
  (t*b - c*u^2/4)*Real.exp (-(u^2/(4*t))*a)

theorem radius_primitive (ht : 0 < t) (a b c u : ℝ) :
    HasDerivAt (radiusPrimitive a b c t)
      (-(u/2) * ((a*b+c - u^2/(4*t)*(a*c))*Real.exp (-(u^2/(4*t))*a))) u := by
  have h := (hasDerivAt_id' u).pow 2
  have hh := (((h.const_mul c).div_const 4).const_sub (t*b)).mul
    (((h.div_const (4*t)).neg.mul_const a).exp)
  convert hh using 1
  simp only [Pi.pow_apply,Pi.neg_apply]
  field_simp
  ring

theorem radius_primitive_zero (a b c t : ℝ) :
    radiusPrimitive a b c t 0 = t*b := by simp [radiusPrimitive]

theorem radius_kernel_one (g p : ℝ → ℝ) (t u : ℝ) :
    radiusKernel g p (u^2/(4*t)) 1 = g 1 * halfGaussian (t/p 1) u := by
  unfold radiusKernel halfGaussian
  rw [show -(u^2/(4*t))*p 1 = -(1/(4*(t/p 1)))*u^2 by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermNormal -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)

def radiusNormal (f p : ℝ → ℝ) (t u : ℝ) :=
  -(u/2)*radiusFirst (f*p) p (u^2/(4*t)) 1

theorem normal_cont (f p : ℝ → ℝ) (t : ℝ) : Continuous (radiusNormal f p t) := by
  unfold radiusNormal radiusFirst
  fun_prop

include hf hp in
theorem normal_derivative (ht : 0 < t) (u : ℝ) :
    HasDerivAt (radiusPrimitive (p 1) (deriv f 1) (f 1 * deriv p 1) t)
      (radiusNormal f p t u) u := by
  convert radius_primitive ht (p 1) (deriv f 1) (f 1 * deriv p 1) u using 1
  rw [radiusNormal,radiusFirst,deriv_mul (hf.differentiable (by simp) 1)
    (hp.differentiable (by simp) 1),Pi.mul_apply]
  ring

include hf hp in
theorem normal_integral (ht : 0 < t) :
    (∫ u in Ioc (0:ℝ) 1, radiusNormal f p t u) =
      radiusPrimitive (p 1) (deriv f 1) (f 1*deriv p 1) t 1 - t*deriv f 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => normal_derivative hf hp ht u)
      ((normal_cont f p t).intervalIntegrable _ _), radius_primitive_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermValue -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)

theorem approx_transform (g p : ℝ → ℝ) (t : ℝ) :
    (∫ r in Ioo (0:ℝ) 1, radiusApprox g p t r) =
      (∫ u in Ioc (0:ℝ) 1, radiusProfile g p t u)/2 := by
  have h := slack_polar (radiusProfile g p t)
  rw [slack_integral (radius_profile_cont _ _ _)] at h
  unfold radiusApprox
  apply mul_right_cancel₀ Real.pi_pos.ne'
  linarith

def radiusLeading (f p : ℝ → ℝ) (t : ℝ) :=
  (f 1*p 1)*(Real.sqrt π*Real.sqrt (t/p 1))/2 - t*deriv f 1/2

def radiusTail (f p : ℝ → ℝ) (t : ℝ) :=
  (radiusPrimitive (p 1) (deriv f 1) (f 1*deriv p 1) t 1 -
    f 1*p 1*imageTail (t/p 1))/2

include hf hp in
theorem approx_value (ht : 0 < t) (ha : 0 < p 1) :
    (∫ r in Ioo (0:ℝ) 1, radiusApprox (f*p) p t r) =
      radiusLeading f p t + radiusTail f p t := by
  have he : radiusProfile (f*p) p t =
      fun u => (f 1*p 1)*halfGaussian (t/p 1) u + radiusNormal f p t u := by
    funext u
    rw [radiusProfile,radius_kernel_one,Pi.mul_apply,radiusNormal]
    ring
  have hi : IntegrableOn (radiusNormal f p t) (Ioc 0 1) :=
    ((normal_cont f p t).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [approx_transform,he,integral_add ((halfGaussian_int (div_pos ht ha)).const_mul
    (f 1*p 1)).integrableOn hi,integral_const_mul,halfGaussian_truncated (div_pos ht ha),
    normal_integral hf hp ht,radiusLeading,radiusTail]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermEndpoint -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)

theorem radius_endpoint (hd : 0 < d) (ha : d ≤ a) (ht : t ∈ Ioo (0:ℝ) 1) :
    Real.exp (-(1/(4*t))*a) ≤ (256/d^2)*(t*Real.sqrt t) := by
  have h := ht.1
  let v := d/(4*t)
  have hv : 0 ≤ v := by unfold v; positivity
  have he : v^2 * Real.exp (-v) ≤ 16 := by
    have he' := (show v^2 ≤ (1+v)^2 by nlinarith).trans (flux_polynomial hv)
    refine (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))
  have hv' : 0 < v := by unfold v; positivity
  have hu : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg t,ht.2]
  calc
    _ ≤ Real.exp (-v) := by
      rw [Real.exp_le_exp]
      unfold v
      field_simp
      linarith
    _ ≤ 16/v^2 := (le_div_iff₀' (by positivity)).mpr he
    _ = 256/d^2*(t*t) := by unfold v;field_simp;ring
    _ ≤ _ := by gcongr

theorem radius_primitive_bound (hd : 0 < d) (ha : d ≤ a) (ht : t ∈ Ioo (0:ℝ) 1)
    (hb : |b| ≤ M) (hc : |c| ≤ M) :
    ‖radiusPrimitive a b c t 1‖ ≤ 2*M * ((256/d^2)*(t*Real.sqrt t)) := by
  have hm := (abs_nonneg _).trans hb
  rw [radiusPrimitive,one_pow,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ?_ (radius_endpoint hd ha ht) (Real.exp_pos _).le (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos ht.1,mul_one,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  nlinarith [ht.2,abs_nonneg b]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermTail -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)

def radiusTailCost (M d : ℝ) :=
  (2*M*(256/d^2) + M * (8/d * (Real.sqrt π * Real.sqrt (2/d)))) / 2

theorem radius_image_tail (hd : 0 < d) (ha : d ≤ a) (ht : 0 < t) :
    imageTail (t/a) ≤ 8/d * (Real.sqrt π * Real.sqrt (2/d)) * (t*Real.sqrt t) := by
  have hp := hd.trans_le ha
  refine (imageTail_le (div_pos ht hp)).trans ?_
  calc
    _ ≤ 8*(t/d)*(Real.sqrt π * Real.sqrt (2*(t/d))) := by gcongr
    _ = _ := by
      rw [show 2*(t/d) = 2/d*t by ring,Real.sqrt_mul (by positivity : 0 ≤ 2/d)]
      ring

theorem radius_tail_bound (hd : 0 < d) (ha : d ≤ p 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hb : |deriv f 1| ≤ M) (hc : |f 1*deriv p 1| ≤ M) (hg : |f 1*p 1| ≤ M) :
    ‖radiusTail f p t‖ ≤ radiusTailCost M d * (t*Real.sqrt t) := by
  have hm := (abs_nonneg _).trans hb
  have he := radius_primitive_bound hd ha ht hb hc
  have hj := mul_le_mul hg (radius_image_tail hd ha ht.1) (imageTail_nonneg _) hm
  rw [radiusTail,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul,Real.norm_eq_abs (f 1*p 1),Real.norm_of_nonneg (imageTail_nonneg _)]
  unfold radiusTailCost
  linarith only [he,hj]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusTermExpansion -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {b c : ℝ} (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)

structure RadiusData (f p : ℝ → ℝ) (M d : ℝ) : Prop extends RadiusBounds (f*p) p M d where
  normal : |deriv f 1| ≤ M
  density : |f 1*deriv p 1| ≤ M
  amplitude : |f 1*p 1| ≤ M

def radiusRemainderCost (M d : ℝ) :=
  2*radiusCost M d * (8*(2/d)) * (Real.sqrt π * Real.sqrt (4/d)/2)

def radiusError (M d : ℝ) := radiusRemainderCost M d + radiusTailCost M d

include hf hp in
theorem radial_expansion (h : RadiusData f p M d) (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖(∫ r in Ioo 0 1, radiusSample (f*p) p t r) - radiusLeading f p t‖ ≤
      radiusError M d * (t*Real.sqrt t) := by
  have hd := h.positive
  have ha := h.low 1 (right_mem_Icc.mpr zero_le_one)
  have he := radius_remainder (g := f*p) (hf.mul hp) hp h.toRadiusBounds ht.1
  rw [approx_value hf hp ht.1 (hd.trans_le ha),← sub_sub,wallScale,
    show 2*(2*t/d) = 4/d*t by ring,Real.sqrt_mul (by positivity : 0 ≤ 4/d)] at he
  have hj := radius_tail_bound hd ha ht h.normal h.density h.amplitude
  have e := (norm_add_le _ _).trans (add_le_add he hj)
  rw [sub_add_cancel] at e
  refine e.trans_eq ?_
  unfold radiusError radiusRemainderCost
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusFamilyJets -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G P F : E → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hp : ContDiff ℝ ∞ (Function.uncurry P))

include hf in
theorem radius_deriv_joint :
    ContDiff ℝ ∞ (Function.uncurry (fun i => deriv (F i))) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : E × ℝ => F p.1)) :=
    hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have h' := (h.fderiv (n := ∞) contDiff_snd (by simp)).clm_apply
    (contDiff_const (c := (1:ℝ)))
  exact h'

include hf in
theorem radius_smooth (i : E) : ContDiff ℝ ∞ (F i) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

def radiusBudget (f p : ℝ → ℝ) (r : ℝ) :=
  |deriv f r| + |f r * deriv p r| + |f r*p r| + |deriv (f*p) r| +
    |(f*p) r * deriv p r| + |deriv (deriv (f*p)) r| +
    |2*deriv (f*p) r * deriv p r + (f*p) r * deriv (deriv p) r| +
    |(f*p) r * deriv p r ^ 2|

include hf hp in
theorem radius_budget_cont :
    Continuous (fun v : E × ℝ => radiusBudget (F v.1) (P v.1) v.2) := by
  have ho : ContDiff ℝ ∞ (Function.uncurry (fun i => F i * P i)) := hf.mul hp
  have h₁ := (radius_deriv_joint hf).continuous
  have h₂ := (radius_deriv_joint hp).continuous
  have h₃ := (radius_deriv_joint ho).continuous
  have h₄ := (radius_deriv_joint (radius_deriv_joint ho)).continuous
  have h₅ := (radius_deriv_joint (radius_deriv_joint hp)).continuous
  exact ((((((h₁.abs.add (hf.continuous.mul h₂).abs).add ho.continuous.abs).add h₃.abs).add
    (ho.continuous.mul h₂).abs).add h₄.abs).add
    (((continuous_const.mul h₃).mul h₂).add (ho.continuous.mul h₅)).abs).add
    (ho.continuous.mul (h₂.pow 2)).abs

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusFamilyControl -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G P F : E → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hp : ContDiff ℝ ∞ (Function.uncurry P))

theorem radius_budget_bounds (h : radiusBudget f p r ≤ M) :
    |deriv f r| ≤ M ∧ |f r*deriv p r| ≤ M ∧ |f r*p r| ≤ M ∧
    |deriv (f*p) r| ≤ M ∧ |(f*p) r * deriv p r| ≤ M ∧ |deriv (deriv (f*p)) r| ≤ M ∧
    |2*deriv (f*p) r * deriv p r + (f*p) r * deriv (deriv p) r| ≤ M ∧
    |(f*p) r * deriv p r ^ 2| ≤ M := by
  have he (a b c d e f g h : ℝ)
      (hh : |a|+|b|+|c|+|d|+|e|+|f|+|g|+|h| ≤ M) :
      |a| ≤ M ∧ |b| ≤ M ∧ |c| ≤ M ∧ |d| ≤ M ∧ |e| ≤ M ∧ |f| ≤ M ∧ |g| ≤ M ∧ |h| ≤ M := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith [abs_nonneg a,abs_nonneg b,abs_nonneg c,abs_nonneg d,
        abs_nonneg e,abs_nonneg f,abs_nonneg g,abs_nonneg h]
  exact he _ _ _ _ _ _ _ _ h

theorem budget_data (hd : 0 < d) (hl : ∀ r ∈ Icc (0:ℝ) 1, d ≤ p r)
    (h : ∀ r ∈ Icc (0:ℝ) 1, radiusBudget f p r ≤ M) : RadiusData f p M d := by
  have he := fun r hr => radius_budget_bounds (h r hr)
  obtain ⟨a,b,c,e,j,_⟩ := he 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨⟨hd,(abs_nonneg _).trans a,hl,e,j,?_,?_,?_⟩,a,b,c⟩
  · exact fun r hr => (he r hr).2.2.2.2.2.1
  · exact fun r hr => (he r hr).2.2.2.2.2.2.1
  · exact fun r hr => (he r hr).2.2.2.2.2.2.2

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusFamilyCompact -/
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

variable {f g p : ℝ → ℝ} {r v u M : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G P F : E → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F))
variable (hp : ContDiff ℝ ∞ (Function.uncurry P))

include hf hp
theorem compact_radius_data {S : Set E} (hs : IsCompact S) (hn : S.Nonempty)
    (hl : ∀ i ∈ S, ∀ r ∈ Icc (0:ℝ) 1, 0 < P i r) :
    ∃ M d, ∀ i ∈ S, RadiusData (F i) (P i) M d := by
  have hk := hs.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨u,hu,hm⟩ := hk.exists_isMinOn (hn.prod (nonempty_Icc.mpr zero_le_one))
    hp.continuous.continuousOn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (radius_budget_cont hf hp).continuousOn
  refine ⟨M,P u.1 u.2, fun i hi => budget_data (hl _ hu.1 _ hu.2) ?_ ?_⟩
  · exact fun r hr => hm (show (i,r) ∈ S ×ˢ Icc (0:ℝ) 1 from ⟨hi,hr⟩)
  · exact fun r hr => (le_abs_self _).trans (hM (i,r) ⟨hi,hr⟩)

theorem compact_radius_estimate {S : Set E} (hs : IsCompact S) (hn : S.Nonempty)
    (hl : ∀ i ∈ S, ∀ r ∈ Icc (0:ℝ) 1, 0 < P i r) :
    ∃ C : ℝ, ∀ i ∈ S, ∀ t ∈ Ioo (0:ℝ) 1,
      ‖(∫ r in Ioo 0 1, radiusSample (F i * P i) (P i) t r) - radiusLeading (F i) (P i) t‖ ≤
        C*(t*Real.sqrt t) := by
  obtain ⟨M,d,h⟩ := compact_radius_data hf hp hs hn hl
  exact ⟨_,fun i hi _ ht => radial_expansion (radius_smooth hf i)
    (radius_smooth hp i) (h _ hi) ht⟩

end DiskDet.Sobolev.DirichletHeat

end
end
