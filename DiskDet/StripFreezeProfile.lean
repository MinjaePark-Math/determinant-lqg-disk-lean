import DiskDet.OpticalBoundTransport

/-! ## OpticalBoundFault -/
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

variable (h : OpticalBounds w M)

include h
theorem OpticalBounds.fault (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b)
    (hc : b = 0 ∨ b = slack y) :
    ‖rayFault w t b y x‖ ≤ 9*M^5/(16*π*t^2)*(rayPhase b y x+b)*
      (1+scaledPhase w t b y x)*Real.exp (-scaledPhase w t b y x) := by
  have hm := h.pos
  have hv := h.positive hx
  have hv' := h.positive hy
  have he : opticalRay w t b y x / w x ^ 2 =
      w y / w x / (4*π*t) * Real.exp (-scaledPhase w t b y x) := by
    unfold opticalRay scaledPhase
    rw [show -(1/(4*t))*opticalPhase w b y x = -(opticalPhase w b y x / (4*t)) by ring]
    field_simp
  rw [rayFault,norm_mul,he,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul 
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h.ratio hx hy)
      (by positivity : (0:ℝ) ≤ 4*π*t)) (Real.exp_pos _).le)
    (h.transport_error ht hx hy hb hc) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayGaussian -/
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

variable (h : OpticalBounds w M)

theorem polynomial_damping {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^2 * Real.exp (-u) ≤ 16*Real.exp (-(u/2)) := by
  have h₁ : 1+u ≤ 4*Real.exp (u/4) := by linarith [Real.add_one_le_exp (u/4)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,mul_assoc,← Real.exp_add]
  rw [show u/4+u/4 + -u = -(u/2) by ring]
  norm_num

theorem phase_damping {p u A : ℝ} (hp : p ≤ A*u) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ b) :
    (p+b) * (1+u) * Real.exp (-u) ≤ 16*(A+b)*Real.exp (-(u/2)) := by
  have h₁ : p+b ≤ (A+b)*(1+u) := by nlinarith
  calc
    _ ≤ (A+b)*(1+u)*(1+u)*Real.exp (-u) := by gcongr
    _ = (A+b)*((1+u)^2*Real.exp (-u)) := by ring
    _ ≤ (A+b)*(16*Real.exp (-(u/2))) :=
      mul_le_mul_of_nonneg_left (polynomial_damping hu) (by positivity)
    _ = _ := by ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecaySquare -/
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

variable (h : OpticalBounds w M)

def opticalCost (M : ℝ) := (9*M^5/π)^2 * (96*M^4)

include h
theorem OpticalBounds.square (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b)
    (hc : b = 0 ∨ b = slack y) :
    rayFault w t b y x ^ 2 ≤
      (9*M^5/π)^2/t^4*((4*M^2*t+b)^2*Real.exp (-scaledPhase w t b y x)) := by
  have hm := h.pos
  have hu : 0 ≤ scaledPhase w t b y x :=
    div_nonneg (h.phase_pos hx hy hb) (by positivity)
  have he := phase_damping (h.potential ht hx hy hb) hu (by positivity) hb
  have ha := h.fault ht hx hy hb hc
  rw [mul_assoc _ _ (1+_),mul_assoc _ _ (Real.exp _)] at ha
  have hv := ha.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← sq_abs,← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,sq (Real.exp _),← Real.exp_add,
    show -(scaledPhase w t b y x / 2) + -(scaledPhase w t b y x / 2) =
      -scaledPhase w t b y x by ring]
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayReflection -/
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

variable (h : OpticalBounds w M)

theorem reflected_damping {u : ℝ} (hm : 1 ≤ M) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hb : b^2 ≤ 16*M^2*t*u) :
    (4*M^2*t+b)^2*Real.exp (-u) ≤ 96*M^4*t * Real.exp (-(u/2)) := by
  have hm' := zero_lt_one.trans_le hm
  have hh : M^2 ≤ M^4 := pow_le_pow_right₀ hm (by decide)
  have h₁ : (4*M^2*t)^2 ≤ 16*M^4*t := by
    rw [show (4*M^2*t)^2 = 16*M^4*t^2 by ring]
    gcongr
    nlinarith
  have h₂ : b^2 ≤ 16*M^4*t*u := hb.trans (by gcongr)
  have he : (4*M^2*t+b)^2 ≤ 96*M^4*t * Real.exp (u/2) := by
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u/2))
      (by positivity : 0 ≤ 96*M^4*t)
    linarith [sq_nonneg (4*M^2*t-b),show 0 ≤ M^4*t*u by positivity,show 0 ≤ M^4*t by positivity]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show u/2 + -u = -(u/2) by ring]

include h
theorem OpticalBounds.split (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) :
    Real.exp (-(scaledPhase w t (slack y) y x/2)) ≤
      halfGaussian (16*(M^2*t)) (slack y)*Real.exp (-(1/(16*(M^2*t)))*‖x-y‖^2) := by
  have hm := h.pos
  have he := h.potential ht hx hy (slack_pos hy).le
  rw [halfGaussian,← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith [ray_distance hx hy,ray_separation hx hy]

theorem OpticalBounds.split_direct (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) :
    Real.exp (-scaledPhase w t 0 y x) ≤ Real.exp (-(1/(16*(M^2*t)))*‖x-y‖^2) := by
  have hm := h.pos
  have he := (phase_floor hx le_rfl y).trans (h.potential ht hx hy (le_refl 0))
  rw [Real.exp_le_exp]
  field_simp
  linarith [sq_nonneg ‖x-y‖]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayRays -/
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

variable (h : OpticalBounds w M)

include h
theorem OpticalBounds.direct (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) :
    rayFault w t 0 y x ^ 2 ≤ opticalCost M/t^2 * Real.exp (-(1/(16*(M^2*t)))*‖x-y‖^2) := by
  have hm := h.pos
  refine (h.square ht hx hy le_rfl (Or.inl rfl)).trans ?_
  rw [← mul_assoc,add_zero]
  refine mul_le_mul ?_ (h.split_direct ht hx hy) (by positivity) (by unfold opticalCost; positivity)
  unfold opticalCost
  calc
    _ = (9*M^5/π)^2*(16*M^4)/t^2 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem OpticalBounds.reflected (ht : 0 < t) (ht' : t ≤ 1) (hx : x ∈ D) (hy : y ∈ D) :
    rayFault w t (slack y) y x ^ 2 ≤ opticalCost M/t^3 * halfGaussian (16*(M^2*t)) (slack y) *
      Real.exp (-(1/(16*(M^2*t)))*‖x-y‖^2) := by
  have hm := h.pos
  have hb := (slack_pos hy).le
  have hu : 0 ≤ scaledPhase w t (slack y) y x :=
    div_nonneg (h.phase_pos hx hy hb) (by positivity)
  have hd := (ray_separation hx hy).trans (mul_le_mul_of_nonneg_left
    (h.potential ht hx hy hb) (by norm_num : (0:ℝ) ≤ 4))
  have he := reflected_damping h.heavy ht ht' hu (b := slack y) (by linarith)
  refine (h.square ht hx hy hb (Or.inr rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (h.split ht hx hy) (by positivity))) (by positivity : (0:ℝ) ≤ (9*M^5/π)^2/t^4)).trans_eq ?_
  unfold opticalCost
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecaySource -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

def opticalFee (M K : ℝ) := 2*K^2*opticalCost M

theorem opticalFee_nonneg (M K : ℝ) : 0 ≤ opticalFee M K := by
  unfold opticalFee opticalCost
  positivity

include hs h hk in
theorem optical_source_bound (ht : t ∈ Ioo 0 T) (ht' : t ≤ 1) (hx : x ∈ D) (hy : y ∈ D) :
    kernelResidual T σ (opticalImage (metricRoot σ) q) t y x ^ 2 ≤
      opticalFee M K/t^3 * (t+halfGaussian (16*(M^2*t)) (slack y)) *
      Real.exp (-(1/(16*(M^2*t)))*‖x-y‖^2) := by
  have hp := ht.1
  have hu : q y ^ 2 ≤ K^2 := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk _ hy) 2
  have ha {A B a b : ℝ} (hA : a^2 ≤ A) (hB : b^2 ≤ B) :
      (a-b)^2 ≤ 2*(A+B) := by linarith [sq_nonneg (a+b)]
  rw [optical_residual hs ht,mul_pow]
  refine (mul_le_mul hu (ha (h.direct hp hx hy) (h.reflected hp ht' hx hy))
    (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  unfold opticalFee
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayInner -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

include hs hq
theorem optical_source_cont (T t : ℝ) :
    Continuous (Function.uncurry (kernelResidual T σ (opticalImage (metricRoot σ) q) t)) := by
  have hw := metricRoot_smooth hs
  refine residual_cont hs (optical_slices hw hq) ?_ t
  intro s hs' y x
  exact (optical_regular hw hq hs'.1 y x).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))

include h hk
theorem optical_source_inner (ht : t ∈ Ioo 0 T) (ht' : t ≤ 1) (hy : y ∈ D) :
    (∫ x in D, kernelResidual T σ (opticalImage (metricRoot σ) q) t y x ^ 2) ≤
      opticalFee M K/t^3 * (t+halfGaussian (16*(M^2*t)) (slack y)) * (16*π*(M^2*t)) := by
  let c := opticalFee M K/t^3 * (t+halfGaussian (16*(M^2*t)) (slack y))
  have hp := ht.1
  have hm := h.pos
  have hf := opticalFee_nonneg M K
  have hv : 0 < M^2*t := by positivity
  have he := (shifted_int hv y).const_mul c
  rw [← shifted_gaussian hv y,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := D) he (ae_of_all _ fun _ => ?_))
  · exact setIntegral_mono_on (disk_int ((column_cont (optical_source_cont hq hs T t) y).pow 2))
      he.integrableOn measurableSet_ball (fun _ hx => optical_source_bound hs h hk ht ht' hx hy)
  · simp only [Pi.zero_apply,halfGaussian]
    positivity

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayTotal -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

theorem optical_strip (ht : 0 < t) (hm : 0 < M) :
    (∫ y in D, t+halfGaussian (16*(M^2*t)) (slack y)) ≤
    π*t + π*(Real.sqrt π * Real.sqrt (16*(M^2*t))) := by
  have hc : Continuous (halfGaussian (16*(M^2*t))) := by unfold halfGaussian; fun_prop
  rw [integral_add (disk_int (continuous_const (y := t)))
    (disk_int (show Continuous (fun y => halfGaussian (16*(M^2*t)) (slack y)) from hc.comp slack_smooth.continuous)),
    setIntegral_const,smul_eq_mul,slack_integral hc,halfGaussian_truncated (by positivity)]
  have he : volume.real D = π := by simp [Measure.real,D]
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (imageTail_nonneg _))
    Real.pi_pos.le)

include hs hq h hk
theorem optical_source_total (ht : t ∈ Ioo 0 T) (ht' : t ≤ 1) :
    residualSize T σ (opticalImage (metricRoot σ) q) t ≤
      opticalFee M K/t^3 * (π*t+π*(Real.sqrt π * Real.sqrt (16*(M^2*t)))) *
        (16*π*(M^2*t)) := by
  have hp := ht.1
  have hm := h.pos
  have hf := opticalFee_nonneg M K
  have hc : Continuous (halfGaussian (16*(M^2*t))) := by unfold halfGaussian; fun_prop
  have hv := integral_column_cont
    (F := fun y x => kernelResidual T σ (opticalImage (metricRoot σ) q) t y x ^ 2)
      ((optical_source_cont hq hs T t).pow 2) measurableSet_ball (Subset.refl _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (optical_strip hp hm) (by positivity : 0 ≤ opticalFee M K/t^3))
    (by positivity : 0 ≤ 16*π*(M^2*t)))
  rw [← integral_const_mul,← integral_mul_const]
  exact setIntegral_mono_on (disk_int hv) (disk_int
    ((continuous_const.mul (continuous_const.add (hc.comp slack_smooth.continuous))).mul
      continuous_const)) measurableSet_ball (fun _ hy => optical_source_inner hq hs h hk ht ht' hy)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalDecayScale -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

def opticalBudget (M K : ℝ) :=
  256*π^2*M^2*opticalFee M K*(1+4*Real.sqrt π*M)

include hs hq h hk
theorem optical_source_scaled (hu : s ∈ Ioo (0:ℝ) 1) :
    (4*s^3)^2 * residualSize 1 σ (opticalImage (metricRoot σ) q) (s^4) ≤
      opticalBudget M K := by
  have hp := hu.1
  have hm := h.pos
  have hf := opticalFee_nonneg M K
  have ht := quartic_time hu
  refine (mul_le_mul_of_nonneg_left (optical_source_total hq hs h hk ht ht.2.le)
    (sq_nonneg _)).trans ?_
  rw [show (16:ℝ)*(M^2*s^4) = (4*M*s^2)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold opticalBudget
  calc
    _ = 256*π^2*M^2*opticalFee M K*(s^2+4*Real.sqrt π*M) := by field_simp; ring
    _ ≤ _ := by
      have htt : s^2 ≤ 1 := pow_le_one₀ hp.le hu.2.le
      gcongr

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceRow -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

def opticalRow (i : ℕ) (s : ℝ) := kernelRow Rσ (Sσ (s^4)).continuous i

def opticalForce (i : ℕ) (s : ℝ) :=
  (4*s^3) • kernelRow Rσ (optical_source_cont hq hs 1 (s^4)) i

include hs hq in
theorem optical_joint (s : ℝ) (hu : s ∈ Ioo 0 T) (y x : ℂ) :
    ContDiffAt ℝ 1 (spaceTime Gσ) (s,y,x) :=
  (optical_regular (metricRoot_smooth hs) hq hu.1 y x).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))

theorem opticalRow_derivative (hu : s ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    HasDerivAt (opticalRow hq hs i)
      (opticalForce hq hs i s - (4*s^3*minMax σ i) • opticalRow hq hs i s) s := by
  have hh := row_equation hs Sσ (optical_joint hq hs)
    (fun _ _ y _ hx => optical_boundary _ _ _ y hx) (quartic_time hu) i
  have hd : HasDerivAt (fun x : ℝ => x^4) (4*s^3) s := by
    simpa using (hasDerivAt_id' s).pow 4
  have he := hh.scomp (h := fun x : ℝ => x^4) s hd
  rw [smul_sub,← mul_smul] at he
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceInitial -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

include h hk
theorem opticalForce_bound (hu : s ∈ Ioo (0:ℝ) 1) (S : Finset ℕ) :
    ∑ i ∈ S, ‖opticalForce hq hs i s‖^2 ≤ opticalBudget M K := by
  have hp := hu.1
  simp only [opticalForce,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*s^3),
    mul_pow,← Finset.mul_sum]
  rw [← mul_pow]
  exact (mul_le_mul_of_nonneg_left (kernelRow_bessel Rσ (optical_source_cont hq hs 1 (s^4)) S)
    (sq_nonneg _)).trans (optical_source_scaled hq hs h hk hu)

theorem optical_initial (i : ℕ) :
    Tendsto (opticalRow hq hs i) (𝓝[>] 0) (𝓝 (probeMode Rσ Rq i)) := by
  have ha (s : ℝ) (hu : s ∈ Ioo 0 1) : ‖opticalForce hq hs i s‖^2 ≤ opticalBudget M K := by
    simpa only [Finset.sum_singleton] using opticalForce_bound hq hs h hk hu {i}
  obtain ⟨u,hu⟩ := quartic_existence (a := opticalRow hq hs i) (r := opticalForce hq hs i)
    (minMax_pos Rσ i).le zero_lt_one (fun _ he => opticalRow_derivative hq hs he i) ha
  have he : u ∈ diskSpace Rσ := by
    apply (show IsClosed (diskSpace Rσ : Set Plain) from
      Submodule.isClosed_topologicalClosure _).mem_of_tendsto hu
    exact Eventually.of_forall fun s => (disk_support Rσ _).mpr
      (kernelRow_supported Rσ (Sσ (s^4)).continuous i)
  have hi : u = probeMode Rσ Rq i := by
    apply initial_unique Rσ he (initial_probe Rσ Rq i)
    intro f
    exact tendsto_nhds_unique (hu.inner tendsto_const_nhds)
      ((initial_weak Rσ Rq (fun s => (Sσ s).continuous)
        (symmetric_data hq hs).1 f i).comp quartic_zero)
  rwa [← hi]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceComparison -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

variable {C : ℝ}

include hq h hk
theorem optical_compare_quartic (hu : s ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (hc : ∀ t, 0 < t → heat σ t ≤ C/t) :
    |kernelDiagonal (diskImage (inverseWidth σ) q) (s^4) - localHeat Rσ q (s^4)| ≤
      2*(Real.sqrt C * Real.sqrt (opticalBudget M K))/s := by
  have hd (i : ℕ) : ContinuousOn (opticalRow hq hs i) (Ioc 0 s) := fun u hv =>
    (opticalRow_derivative hq hs ⟨hv.1,hv.2.trans_lt hu.2⟩ i).continuousAt.continuousWithinAt
  obtain ⟨ha,he⟩ := quartic_local Rσ Rq hu.1 hC hc (optical_initial hq hs h hk) hd
    (K := opticalBudget M K) (fun u hv => by
      have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hu.2⟩
      exact ⟨fun i => opticalForce hq hs i u,opticalRow_derivative hq hs ht,
        opticalForce_bound hq hs h hk ht⟩)
  have hi : rowTrace Rσ (fun i => opticalRow hq hs i s) = kernelDiagonal Gσ (s^4) :=
    kernel_trace_integral Rσ (Sσ (s^4)).continuous ha
  rwa [hi,(symmetric_data hq hs).2] at he

theorem optical_compare (ht : t ∈ Ioo (0:ℝ) 1) (hC : 0 < C)
    (hc : ∀ t, 0 < t → heat σ t ≤ C/t) :
    |kernelDiagonal (diskImage (inverseWidth σ) q) t - localHeat Rσ q t| ≤
      2*(Real.sqrt C * Real.sqrt (opticalBudget M K))/Real.sqrt (Real.sqrt t) := by
  have hp := ht.1
  have hh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : Real.sqrt x < 1 := by
    nlinarith [Real.sq_sqrt hx]
  have hu : Real.sqrt (Real.sqrt t) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,hh (by positivity) (hh hp.le ht.2)⟩
  have hi := optical_compare_quartic hq hs h hk hu hC hc
  rwa [show (Real.sqrt (Real.sqrt t))^4 = t by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]] at hi

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceError -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

include hq hs
theorem optical_error :
    (fun t => localHeat Rσ q t - kernelDiagonal (diskImage (inverseWidth σ) q) t) =O[𝓝[>] 0]
      (fun t : ℝ => t^(-(1/4:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := heat_bound Rσ
  obtain ⟨M,hM⟩ := optical_bounds_exist (metricRoot_smooth hs) (fun x _ => metricRoot_pos σ x)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn Rq
  apply IsBigO.of_bound (2*(Real.sqrt C * Real.sqrt (opticalBudget M K)))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hp := ht.1
  rw [Real.norm_eq_abs,abs_sub_comm,Real.rpow_neg hp.le,
    Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,
    show t^(1/4:ℝ) = Real.sqrt (Real.sqrt t) by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      norm_num]
  exact optical_compare hq hs hM (fun z hz => hK z (ball_subset_closedBall hz))
    ht hC (fun t hp => (hc t hp).2)

omit hq in
theorem optical_heat_error :
    (fun t => heat σ t - kernelDiagonal (diskImage (inverseWidth σ) (fun _ => 1)) t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/4:ℝ))) := by
  refine (optical_error (q := fun _ => 1) contDiff_const hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [localHeat,one_mul,diagonal_integral Rσ (show 0 < t from ht)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceSkin -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

def diskDensity (σ : ℂ → ℝ) (x : ℂ) := Real.exp (2*σ x)
def integratedProbe (σ q : ℂ → ℝ) (x : ℂ) := q x * diskDensity σ x
def stripProfile (a t u : ℝ) := Real.exp (-(a/(4*t))*u^2)
def skinMass (σ q : ℂ → ℝ) (t : ℝ) :=
  ∫ y in D, integratedProbe σ q y * stripProfile (diskDensity σ y) t (slack y)

theorem density_positive (σ : ℂ → ℝ) (x : ℂ) : 0 < diskDensity σ x := Real.exp_pos _

include hs in
theorem density_regular : ContDiff ℝ ∞ (diskDensity σ) := by
  unfold diskDensity
  fun_prop

include hq hs in
theorem integrated_regular : ContDiff ℝ ∞ (integratedProbe σ q) :=
  hq.mul (density_regular hs)

theorem strip_half (a : ℝ) (t u : ℝ) :
    stripProfile a t u = halfGaussian (t/a) u := by
  unfold stripProfile halfGaussian
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem optical_value (σ q : ℂ → ℝ) (t : ℝ) (y : ℂ) :
    diskImage (inverseWidth σ) q t y y =
      (integratedProbe σ q y - integratedProbe σ q y *
        stripProfile (diskDensity σ y) t (slack y))/(4*π*t) := by
  simp [diskImage,imageFactor,integratedProbe,diskDensity,stripProfile,inverseWidth]
  rw [show -(Real.exp (2*σ y)/4*slack y*slack y*t⁻¹) =
    -(Real.exp (2*σ y)/(4*t))*slack y^2 by ring]
  ring_nf

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalTraceFormula -/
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

variable (hs : ContDiff ℝ ∞ σ) (h : OpticalBounds (metricRoot σ) M)
variable (hk : ∀ z ∈ D, ‖q z‖ ≤ K)

local notation "Rσ" => hs.continuous.continuousOn
local notation "Rq" => hq.continuous.continuousOn
local notation "Gσ" => opticalImage (metricRoot σ) q
local notation "Sσ" => optical_slices (metricRoot_smooth hs) hq

include hs hq
theorem optical_diagonal_formula (t : ℝ) :
    kernelDiagonal (diskImage (inverseWidth σ) q) t =
      averageArea (integratedProbe σ q)/t - skinMass σ q t/(4*π*t) := by
  have hc := (integrated_regular hq hs).continuous
  have hd := (density_regular hs).continuous
  have he := slack_smooth.continuous
  have hf : Continuous (fun y => integratedProbe σ q y *
      stripProfile (diskDensity σ y) t (slack y)) := by
    unfold stripProfile
    fun_prop
  unfold kernelDiagonal
  simp_rw [optical_value]
  rw [integral_div,integral_sub (disk_int hc) (disk_int hf),averageArea,skinMass]
  ring

theorem optical_local_formula :
    (fun t => localHeat Rσ q t - (averageArea (integratedProbe σ q)/t -
      skinMass σ q t/(4*π*t))) =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/4:ℝ))) := by
  simpa only [optical_diagonal_formula hq hs] using optical_error hq hs

omit hq in
theorem optical_heat_formula :
    (fun t => heat σ t - (leadingArea σ/t - skinMass σ (fun _ => 1) t/(4*π*t)))
      =O[𝓝[>] 0] (fun t : ℝ => t^(-(1/4:ℝ))) := by
  have he : averageArea (integratedProbe σ (fun _ => 1)) = leadingArea σ := by
    simp only [averageArea,integratedProbe,one_mul,diskDensity,leadingArea,diskArea]
  simpa only [optical_diagonal_formula contDiff_const hs,he] using optical_heat_error hs

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripFreezeLipschitz -/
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

theorem exp_strip_one (hd : 0 < d) (hu : 0 ≤ u) (ha : 2*d ≤ a) :
    Real.exp (-(a*u)) - Real.exp (-(c*u)) ≤
      ‖a-c‖/d * Real.exp (-(d*u)) := by
  by_cases he : c ≤ a
  · exact le_trans (sub_nonpos.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right he hu)))) (by positivity)
  have hv : 0 ≤ c-a := by linarith
  have h₁ := Real.add_one_le_exp ((a-c)*u)
  have h₂ : d*u ≤ Real.exp ((a-d)*u) := by
    nlinarith [Real.add_one_le_exp ((a-d)*u)]
  have h₃ : u * Real.exp (-(a*u)) ≤ Real.exp (-(d*u))/d := by
    rw [le_div_iff₀ hd]
    refine le_trans (b := d*u * Real.exp (-(a*u))) (by exact le_of_eq (by ring)) ?_
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,show (a-d)*u + -(a*u) = -(d*u) by ring]
  have h₄ : Real.exp ((a-c)*u)*Real.exp (-(a*u)) = Real.exp (-(c*u)) := by
    rw [← Real.exp_add,show (a-c)*u + -(a*u) = -(c*u) by ring]
  rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : a-c ≤ 0)]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(a*u))).le,
    mul_le_mul_of_nonneg_left h₃ hv]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## StripFreezeProfile -/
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

theorem exp_strip_abs (hd : 0 < d) (hu : 0 ≤ u) (ha : 2*d ≤ a) (hc : 2*d ≤ c) :
    ‖Real.exp (-(a*u)) - Real.exp (-(c*u))‖ ≤
      ‖a-c‖/d * Real.exp (-(d*u)) := by
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨exp_strip_one hd hu ha,by rw [norm_sub_rev a c]; exact exp_strip_one hd hu hc⟩

theorem strip_lipschitz (hd : 0 < d) (ht : 0 < t) (ha : 2*d ≤ a) (hc : 2*d ≤ c) (u : ℝ) :
    ‖stripProfile a t u - stripProfile c t u‖ ≤
      ‖a-c‖/d * stripProfile d t u := by
  have he (v : ℝ) : stripProfile v t u = Real.exp (-(v*(u^2/(4*t)))) := by
    unfold stripProfile
    ring_nf
  simp only [he]
  exact exp_strip_abs hd (by positivity) ha hc

theorem strip_major (ht : 0 < t) (ha : 2*d ≤ a) (hd : 0 < d) (u : ℝ) :
    ‖stripProfile a t u‖ ≤ stripProfile d t u := by
  unfold stripProfile
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  gcongr
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end
