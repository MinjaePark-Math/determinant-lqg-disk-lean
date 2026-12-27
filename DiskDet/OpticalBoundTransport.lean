import DiskDet.LocalRimOrder

/-! ## SymmetricDiskKernel -/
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

def opticalPhase (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) := w x * w y * rayPhase b y x

def opticalRay (w : ℂ → ℝ) (t b : ℝ) (y x : ℂ) :=
  (w x * w y / (4*π*t)) * Real.exp (-(1/(4*t)) * opticalPhase w b y x)

def opticalImage (w q : ℂ → ℝ) (t : ℝ) (y x : ℂ) :=
  q y * (opticalRay w t 0 y x - opticalRay w t (slack y) y x)

theorem optical_boundary (w q : ℂ → ℝ) (t : ℝ) (y : ℂ) (hx : ‖x‖ = 1) :
    opticalImage w q t y x = 0 := by
  simp [opticalImage,opticalRay,opticalPhase,rayPhase,slack,hx]

include hw in
theorem optical_smooth (b : ℝ) (y : ℂ) : ContDiff ℝ ∞ (opticalPhase w b y) :=
  (hw.mul contDiff_const).mul (ray_smooth b y)

include hw hq in
theorem optical_slices (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (opticalImage w q t)) := by
  have hu : ContDiff ℝ ∞ (fun p : ℂ × ℂ => ‖p.2-p.1‖^2) :=
    ContDiff.norm_sq ℝ (contDiff_snd.sub contDiff_fst)
  have hv := slack_smooth
  change ContDiff ℝ ∞ (fun p : ℂ × ℂ => opticalImage w q t p.1 p.2)
  unfold opticalImage opticalRay opticalPhase rayPhase
  fun_prop

include hw hq in
theorem optical_regular (ht : 0 < t) (y x : ℂ) :
    ContDiffAt ℝ ∞ (spaceTime (opticalImage w q)) (t,y,x) := by
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℂ => ‖p.2.2-p.2.1‖^2) :=
    ContDiff.norm_sq ℝ ((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd))
  have hv := slack_smooth
  have hn : (t,y,x).1 ≠ 0 := ht.ne'
  unfold spaceTime opticalImage opticalRay opticalPhase rayPhase
  fun_prop (disch := first | exact hn | positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskWidth -/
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

def mixedWidth (w : ℂ → ℝ) (x y : ℂ) := w x * w y / 4

theorem optical_freeze (w q : ℂ → ℝ) (t : ℝ) (y x : ℂ) :
    opticalImage w q t y x = diskImage (mixedWidth w x) q t y x := by
  have he (b : ℝ) : -(1/(4*t)) * opticalPhase w b y x =
      -mixedWidth w x y * ‖y-x‖^2 * t⁻¹ + -(mixedWidth w x y * b * slack x * t⁻¹) := by
    unfold opticalPhase rayPhase mixedWidth
    rw [norm_sub_rev x y]
    ring
  unfold opticalImage opticalRay diskImage imageFactor
  rw [he,he,Real.exp_add,Real.exp_add,mul_zero,zero_mul,zero_mul,neg_zero,Real.exp_zero]
  unfold mixedWidth
  ring

theorem optical_diagonal (w q : ℂ → ℝ) (t : ℝ) :
    kernelDiagonal (opticalImage w q) t =
      kernelDiagonal (diskImage (fun y => w y*w y/4) q) t := by
  unfold kernelDiagonal
  simp_rw [optical_freeze]
  rfl

include hw in
theorem mixed_smooth (x : ℂ) : ContDiff ℝ ∞ (mixedWidth w x) :=
  (contDiff_const.mul hw).div_const _

include hp in
theorem mixed_pos (hx : x ∈ D) : ∀ y ∈ closedBall (0:ℂ) 1, 0 < mixedWidth w x y :=
  fun y hy => div_pos (mul_pos (hp x (ball_subset_closedBall hx)) (hp y hy)) (by norm_num)

include hp hw hq in
theorem optical_profile : zoomProfile (opticalImage w q) (fun x => mixedWidth w x x) q := by
  intro x hx z
  simp_rw [optical_freeze]
  exact image_profile (mixed_smooth hw x) hq (mixed_pos hp hx) x hx z

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskStart -/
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

include hw hp hq in
theorem optical_domination : ∃ W : ℂ → ℝ, (∀ z, 0 ≤ W z) ∧ Integrable W ∧
    zoomBound (opticalImage w q) W := by
  have hk := isCompact_closedBall (0:ℂ) 1
  let a := fun p : ℂ × ℂ => mixedWidth w p.1 p.2
  have ha : Continuous a := by
    unfold a mixedWidth
    have h := hw.continuous
    fun_prop
  have hc : (closedBall (0:ℂ) 1).Nonempty := nonempty_closedBall.mpr zero_le_one
  obtain ⟨u,hu,hmin⟩ := (hk.prod hk).exists_isMinOn (hc.prod hc) ha.continuousOn
  obtain ⟨C,hC⟩ := (hk.prod hk).exists_bound_of_continuousOn
    ((hq.continuous.comp continuous_snd).mul (ha.div_const Real.pi)).continuousOn
  have hC' := (norm_nonneg _).trans (hC u hu)
  have hb : 0 < a u := div_pos (mul_pos (hp _ hu.1) (hp _ hu.2)) (by norm_num)
  refine ⟨fun z => C * Real.exp (-a u * ‖z‖^2),fun z => by positivity,?_,?_⟩
  · have h := (diskGaussian_int hb).const_mul (C * (Real.pi / a u))
    convert h using 1
    funext z
    unfold diskGaussian
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with t ht x hx z hy
    have ht' : 0 < t := ht
    rw [optical_freeze,image_scale ht',norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (image_range (mixed_pos hp hx) ht' hx hy)).trans ?_
    rw [diskGaussian,← mul_assoc,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    have he : (x,zoomPoint t x z) ∈ closedBall (0:ℂ) 1 ×ˢ closedBall (0:ℂ) 1 :=
      ⟨ball_subset_closedBall hx,ball_subset_closedBall hy⟩
    exact mul_le_mul (hC _ he) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hmin he)) (sq_nonneg _)))
      (Real.exp_pos _).le hC'

include hw hp hq in
theorem optical_moments : initialMoments (opticalImage w q) q := by
  obtain ⟨W,hu,hi,hb⟩ := optical_domination hw hq hp
  exact zoom_moments (fun t => (optical_slices hw hq t).continuous) hu hi hb
    (fun _ hx => mixed_pos hp hx _ (ball_subset_closedBall hx)) (optical_profile hw hq hp)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskCalculus -/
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

variable {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

include hf hg in
theorem disk_product (v : ℂ) :
    direction (fun z => f z * g z) v =
      fun z => f z * direction g v z + g z * direction f v z := by
  funext z
  unfold direction
  erw [fderiv_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp

include hf hg in
theorem disk_sum (v : ℂ) :
    direction (fun z => f z + g z) v =
      fun z => direction f v z + direction g v z := by
  funext z
  unfold direction
  erw [fderiv_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

include hf in
theorem disk_exponential (v : ℂ) :
    direction (fun z => Real.exp (f z)) v =
      fun z => Real.exp (f z) * direction f v z := by
  funext z
  unfold direction
  erw [((hf.differentiable (by simp) z).hasFDerivAt.exp).fderiv]
  rfl

include hf in
theorem disk_scale_direction (a : ℝ) (v : ℂ) :
    direction (fun z => a * f z) v = fun z => a * direction f v z := by
  funext z
  unfold direction
  erw [fderiv_const_mul (hf.differentiable (by simp) z)]
  rfl

include hf in
theorem disk_scaled_lap (a : ℝ) (x : ℂ) :
    (Δ (fun z => a * f z)) x = a * (Δ f) x :=
  laplacian_smul a ((hf.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt)

include hf in
theorem disk_exp_lap (a : ℝ) (x : ℂ) :
    (Δ (fun z => Real.exp (a*f z))) x =
      Real.exp (a*f x) * (a*(Δ f) x + a^2*gradientSq f x) := by
  have hs : ContDiff ℝ ∞ (fun z => a*f z) := contDiff_const.mul hf
  rw [lap_direction hs.exp,lap_direction hf,gradientSq]
  simp_rw [disk_exponential hs,disk_product hs.exp (direction_smooth hs _),
    disk_exponential hs,disk_scale_direction hf,disk_scale_direction (direction_smooth hf _)]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskProduct -/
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

variable {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)

def mixedGradient (f g : ℂ → ℝ) (x : ℂ) :=
  direction f 1 x * direction g 1 x +
  direction f Complex.I x * direction g Complex.I x

include hf hg in
theorem disk_gradient_product (x : ℂ) :
    gradientSq (fun z => f z * g z) x =
      f x ^ 2 * gradientSq g x + g x ^ 2 * gradientSq f x +
        2*f x*g x*mixedGradient f g x := by
  simp only [gradientSq,mixedGradient,disk_product hf hg]
  ring

include hf hg in
theorem disk_lap_product (x : ℂ) :
    (Δ (fun z => f z * g z)) x =
      f x * (Δ g) x + g x * (Δ f) x + 2 * mixedGradient f g x := by
  rw [lap_direction (hf.mul hg),lap_direction hf,lap_direction hg,mixedGradient]
  simp_rw [disk_product hf hg,
    disk_sum (hf.mul (direction_smooth hg _)) (hg.mul (direction_smooth hf _)),
    disk_product hf (direction_smooth hg _),disk_product hg (direction_smooth hf _)]
  ring

theorem mixed_ray (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) :
    mixedGradient w (rayPhase b y) x = 2 * fderiv ℝ w x (x-y-b • x) := by
  have he (v : ℂ) : (fderiv ℝ w x) v =
      ⟪(1:ℂ),v⟫_ℝ * direction w 1 x + ⟪Complex.I,v⟫_ℝ * direction w Complex.I x := by
    have hid : v = ⟪(1:ℂ),v⟫_ℝ • (1:ℂ) + ⟪Complex.I,v⟫_ℝ • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hid,map_add,map_smul,map_smul]
    rfl
  rw [mixedGradient,ray_first,ray_first,he]
  simp only [inner_sub_right,real_inner_smul_right]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskDefect -/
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

def rayTilt (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) :=
  w x * ((1-b) * w y - w x) + w y * fderiv ℝ w x (x-y-b • x)

theorem optical_product (w : ℂ → ℝ) (b : ℝ) (y : ℂ) :
    opticalPhase w b y = fun x => w y * (w x * rayPhase b y x) := by
  funext x
  unfold opticalPhase
  ring

theorem ray_lap (b : ℝ) (y x : ℂ) :
    (Δ (rayPhase b y)) x = 4 * (1-b) := by
  rw [lap_direction (ray_smooth b y),ray_second,ray_second,norm_one,Complex.norm_I]
  ring

include hw in
theorem optical_lap_defect (b : ℝ) (y x : ℂ) :
    (Δ (opticalPhase w b y)) x - 4*w x^2 =
      4 * rayTilt w b y x + w y * rayPhase b y x * (Δ w) x := by
  rw [optical_product,disk_scaled_lap (hw.mul (ray_smooth b y)),
    disk_lap_product hw (ray_smooth b y),ray_lap,mixed_ray,rayTilt]
  ring

include hw in
theorem optical_grad_defect (h : b = 0 ∨ b = slack y) (x : ℂ) :
    gradientSq (opticalPhase w b y) x - 4 * w x^2 * opticalPhase w b y x =
      4 * opticalPhase w b y x * rayTilt w b y x +
        (w y * rayPhase b y x)^2 * gradientSq w x := by
  have he : gradientSq (opticalPhase w b y) x =
      w y ^ 2 * gradientSq (fun z => w z * rayPhase b y z) x := by
    rw [optical_product]
    simp only [gradientSq,disk_scale_direction (hw.mul (ray_smooth b y))]
    ring
  have ha : gradientSq (rayPhase b y) x = 4*(1-b)*rayPhase b y x := ray_gradient h x
  rw [he,disk_gradient_product hw (ray_smooth b y),ha,mixed_ray,rayTilt,opticalPhase]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskSpeed -/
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

def metricRoot (σ : ℂ → ℝ) (x : ℂ) := Real.exp (σ x)

variable (hs : ContDiff ℝ ∞ σ)

include hs in
theorem metricRoot_smooth : ContDiff ℝ ∞ (metricRoot σ) := hs.exp

theorem metricRoot_pos (σ : ℂ → ℝ) (x : ℂ) : 0 < metricRoot σ x := Real.exp_pos _

theorem optical_speed (ht : 0 < t) (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) :
    HasDerivAt (fun s => opticalRay w s b y x)
      (opticalRay w t b y x * (opticalPhase w b y x / (4*t^2) - 1/t)) t := by
  have hd (a c : ℝ) (hc : 0 < c) := (hasDerivAt_const t a).div
    ((hasDerivAt_id' t).const_mul c) (by positivity : c*t ≠ 0)
  have h := (hd (w x*w y) (4*π) (by positivity)).mul
    (((hd 1 4 (by norm_num)).neg.mul_const (opticalPhase w b y x)).exp)
  convert h using 1
  unfold opticalRay
  simp only [Pi.div_apply,Pi.neg_apply]
  field_simp
  ring

theorem optical_unweight (σ : ℂ → ℝ) (t b : ℝ) (y : ℂ) :
    unweight σ (opticalRay (metricRoot σ) t b y) =
      fun x => (metricRoot σ y/(4*π*t)) *
        Real.exp (-(1/(4*t))*opticalPhase (metricRoot σ) b y x) := by
  funext x
  rw [unweight,opticalRay,Real.exp_neg]
  change (metricRoot σ x)⁻¹ * _ = _
  rw [← mul_assoc,← mul_div_assoc,inv_mul_cancel_left₀ (metricRoot_pos σ x).ne']

include hs in
theorem optical_spatial (t b : ℝ) (y x : ℂ) :
    spatialPart σ (opticalRay (metricRoot σ) t b y) x =
    -(opticalRay (metricRoot σ) t b y x / (metricRoot σ x)^2) *
      (-(1/(4*t))*(Δ (opticalPhase (metricRoot σ) b y)) x +
        (1/(4*t))^2 * gradientSq (opticalPhase (metricRoot σ) b y) x) := by
  have ha := optical_smooth (metricRoot_smooth hs) b y
  have he : ContDiff ℝ ∞ (fun z => Real.exp (-(1/(4*t))*opticalPhase (metricRoot σ) b y z)) :=
    (contDiff_const.mul ha).exp
  rw [spatialPart,optical_unweight,disk_scaled_lap he,disk_exp_lap ha,Real.exp_neg]
  change (metricRoot σ x)⁻¹ * _ = _
  have hp := metricRoot_pos σ x
  unfold opticalRay
  rw [neg_sq]
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskDeflection -/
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

variable (hs : ContDiff ℝ ∞ σ)

def rayFault (w : ℂ → ℝ) (t b : ℝ) (y x : ℂ) :=
  (opticalRay w t b y x / (w x)^2) *
    (((Δ (opticalPhase w b y)) x - 4*w x^2) / (4*t) -
      (gradientSq (opticalPhase w b y) x - 4*w x^2*opticalPhase w b y x) / (16*t^2))

include hs in
theorem optical_defect (ht : 0 < t) (b : ℝ) (y x : ℂ) :
    deriv (fun s => opticalRay (metricRoot σ) s b y x) t +
      spatialPart σ (opticalRay (metricRoot σ) t b y) x =
        rayFault (metricRoot σ) t b y x := by
  rw [(optical_speed ht _ _ _ _).deriv,optical_spatial hs,rayFault]
  have hp := metricRoot_pos σ x
  field_simp
  ring

theorem spatial_linear {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ (unweight σ f)) (hg : ContDiff ℝ ∞ (unweight σ g)) (a : ℝ) (x : ℂ) :
    spatialPart σ (fun z => a*(f z-g z)) x = a*(spatialPart σ f x - spatialPart σ g x) := by
  have he : unweight σ (fun z => a*(f z-g z)) =
      fun z => a * ((unweight σ f + (-1:ℝ) • unweight σ g) z) := by
    funext z
    simp only [unweight,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hn : ContDiff ℝ ∞ ((-1:ℝ) • unweight σ g) := (contDiff_const (c := (-1:ℝ))).smul hg
  have h₂ {F : ℂ → ℝ} (h : ContDiff ℝ ∞ F) : ContDiffAt ℝ 2 F x :=
    (h.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have hu : ContDiff ℝ ∞ (unweight σ f + (-1:ℝ) • unweight σ g) := hf.add hn
  unfold spatialPart
  rw [he,disk_scaled_lap hu, (h₂ hf).laplacian_add (h₂ hn),
    laplacian_smul (-1) (h₂ hg),smul_eq_mul]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## SymmetricDiskEquation -/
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

variable (hs : ContDiff ℝ ∞ σ)

include hs in
theorem optical_residual (ht : t ∈ Ioo 0 T) (q : ℂ → ℝ) (y x : ℂ) :
    kernelResidual T σ (opticalImage (metricRoot σ) q) t y x =
      q y * (rayFault (metricRoot σ) t 0 y x - rayFault (metricRoot σ) t (slack y) y x) := by
  have hu (b : ℝ) : ContDiff ℝ ∞ (unweight σ (opticalRay (metricRoot σ) t b y)) := by
    rw [optical_unweight]
    exact contDiff_const.mul (contDiff_const.mul
      (optical_smooth (metricRoot_smooth hs) b y)).exp
  have hd := fun b => (optical_speed ht.1 (metricRoot σ) b y x).differentiableAt.hasDerivAt
  have he := ((hd 0).sub (hd (slack y))).const_mul (q y)
  have h : opticalImage (metricRoot σ) q t y =
      fun z => q y*(opticalRay (metricRoot σ) t 0 y z -
        opticalRay (metricRoot σ) t (slack y) y z) := rfl
  rw [kernelResidual,kernelSpeed,if_pos ht,h,spatial_linear (hu 0) (hu (slack y)),
    ← optical_defect hs ht.1,← optical_defect hs ht.1]
  erw [he.deriv]
  ring

include hs hq in
theorem symmetric_data :
    initialMoments (opticalImage (metricRoot σ) q) q ∧
    kernelDiagonal (opticalImage (metricRoot σ) q) =
      kernelDiagonal (diskImage (inverseWidth σ) q) := by
  refine ⟨optical_moments (metricRoot_smooth hs) hq (fun x _ => metricRoot_pos σ x),?_⟩
  have he : (fun y => metricRoot σ y * metricRoot σ y / 4) = inverseWidth σ := by
    funext y
    rw [metricRoot,inverseWidth,two_mul,Real.exp_add]
  funext t
  rw [optical_diagonal,he]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundTaylor -/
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

include hw in
theorem disk_taylor (h : ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M)
    (hx : x ∈ D) (hy : y ∈ D) :
    ‖w y - w x - fderiv ℝ w x (y-x)‖ ≤ M * ‖x-y‖^2 := by
  have hc := convex_ball (0:ℂ) (1:ℝ)
  have hm : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ w) x)) (h x hx)
  have hd := (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he : ∀ z ∈ D ∩ closedBall x ‖x-y‖, ‖fderiv ℝ w z - fderiv ℝ w x‖ ≤ M * ‖x-y‖ := by
    intro z hz
    have hh := hc.norm_image_sub_le_of_norm_fderiv_le (fun v _ => hd v) h hx hz.1
    exact hh.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hz.2) hm)
  have hx' : x ∈ D ∩ closedBall x ‖x-y‖ := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hy' : y ∈ D ∩ closedBall x ‖x-y‖ :=
    ⟨hy,by rw [mem_closedBall,dist_eq_norm,norm_sub_rev]⟩
  refine ((hc.inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hw.differentiable (by simp) z) he hx' hy').trans_eq ?_
  rw [norm_sub_rev y x,sq,mul_assoc]

structure OpticalBounds (w : ℂ → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  heavy : 1 ≤ M
  low : ∀ z ∈ D, 1/M ≤ w z
  high : ∀ z ∈ D, w z ≤ M
  first : ∀ z ∈ D, ‖fderiv ℝ w z‖ ≤ M
  second : ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ w) z‖ ≤ M
  lap : ∀ z ∈ D, ‖(Δ w) z‖ ≤ M
  energy : ∀ z ∈ D, ‖gradientSq w z‖ ≤ M

theorem OpticalBounds.pos (h : OpticalBounds w M) : 0 < M := zero_lt_one.trans_le h.heavy

theorem OpticalBounds.positive (h : OpticalBounds w M) (hx : x ∈ D) : 0 < w x :=
  (div_pos zero_lt_one h.pos).trans_le (h.low x hx)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundExistence -/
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

include hw hp in
theorem optical_bounds_exist : ∃ M, OpticalBounds w M := by
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨u,hu,hmin⟩ := hk.exists_isMinOn (nonempty_closedBall.mpr zero_le_one)
    hw.continuous.continuousOn
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hw.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    ((hw.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn
  obtain ⟨E,hE⟩ := hk.exists_bound_of_continuousOn (jet_lap_cont hw).continuousOn
  obtain ⟨F,hF⟩ := hk.exists_bound_of_continuousOn (gradient_cont hw).continuousOn
  let M := max 1 (max (1/w u) (max A (max B (max C (max E F)))))
  have ha : 1 ≤ M := le_max_left _ _
  have hm := zero_lt_one.trans_le ha
  refine ⟨M,hw,ha,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    refine le_trans ?_ (hmin (ball_subset_closedBall hz))
    rw [div_le_iff₀ hm,mul_comm,← div_le_iff₀ (hp _ hu)]
    unfold M
    simp
  · intro z hz
    exact ((le_abs_self _).trans (hA _ (ball_subset_closedBall hz))).trans (by unfold M; simp)
  · intro z hz
    exact (hB _ (ball_subset_closedBall hz)).trans (by unfold M; simp)
  · intro z hz
    exact (hC _ (ball_subset_closedBall hz)).trans (by unfold M; simp)
  · intro z hz
    exact (hE _ (ball_subset_closedBall hz)).trans (by unfold M; simp)
  · intro z hz
    exact (hF _ (ball_subset_closedBall hz)).trans (by unfold M; simp)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundCancellation -/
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

theorem tilt_cancellation (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) :
    rayTilt w b y x = w x * (w y - w x - fderiv ℝ w x (y-x)) +
      (w y - w x)*fderiv ℝ w x (x-y) - b*w y*(w x + fderiv ℝ w x x) := by
  simp only [rayTilt,map_sub,map_smul,smul_eq_mul]
  ring

theorem phase_floor (hx : x ∈ D) (hb : 0 ≤ b) (y : ℂ) :
    ‖x-y‖^2 ≤ rayPhase b y x :=
  le_add_of_nonneg_right (mul_nonneg hb (slack_pos hx).le)

include h

theorem OpticalBounds.value (hx : x ∈ D) : ‖w x‖ ≤ M := by
  rw [Real.norm_of_nonneg (h.positive hx).le]
  exact h.high _ hx

theorem OpticalBounds.change (hx : x ∈ D) (hy : y ∈ D) : ‖w y - w x‖ ≤ M*‖x-y‖ := by
  rw [norm_sub_rev x y]
  exact (convex_ball (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => h.smooth.differentiable (by simp) v) h.first hx hy

theorem OpticalBounds.linear (hx : x ∈ D) (z : ℂ) : ‖fderiv ℝ w x z‖ ≤ M * ‖z‖ :=
  ((fderiv ℝ w x).le_opNorm z).trans (mul_le_mul_of_nonneg_right (h.first _ hx) (norm_nonneg _))

theorem OpticalBounds.radial (hx : x ∈ D) : ‖w x + fderiv ℝ w x x‖ ≤ 2*M := by
  have hx' := mem_ball_zero_iff.mp hx
  exact (norm_add_le _ _).trans (by nlinarith [h.value hx,h.linear hx x,h.pos])

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundTilt -/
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
theorem OpticalBounds.tilt (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b) :
    ‖rayTilt w b y x‖ ≤ 2*M^2 * (rayPhase b y x + b) := by
  have hm := h.pos
  rw [tilt_cancellation]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,Real.norm_of_nonneg hb]
  calc
    _ ≤ M*(M*‖x-y‖^2) + (M*‖x-y‖)*(M*‖x-y‖) + b*M*(2*M) := by
      gcongr
      · exact h.value hx
      · exact disk_taylor h.smooth h.second hx hy
      · exact h.change hx hy
      · exact h.linear hx _
      · exact h.value hy
      · exact h.radial hx
    _ = 2*M^2*(‖x-y‖^2+b) := by ring
    _ ≤ _ := by gcongr; exact phase_floor hx hb y

theorem OpticalBounds.phase (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b) :
    rayPhase b y x ≤ M^2 * opticalPhase w b y x := by
  have hm := h.pos
  have hp := (sq_nonneg _).trans (phase_floor hx hb y)
  calc
    _ = M^2 * (1/M * (1/M) * rayPhase b y x) := by field_simp
    _ ≤ _ := by
      unfold opticalPhase
      have hx' := h.positive hx
      gcongr
      · exact h.low _ hx
      · exact h.low _ hy

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundLaplacian -/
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
theorem OpticalBounds.lap_error (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b) :
    ‖(Δ (opticalPhase w b y)) x - 4*w x^2‖ ≤ 9*M^2*(rayPhase b y x+b) := by
  have hm := h.pos
  have hp := (sq_nonneg _).trans (phase_floor hx hb y)
  rw [optical_lap_defect h.smooth]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_of_nonneg hp,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  calc
    _ ≤ 4*(2*M^2*(rayPhase b y x+b)) + M*rayPhase b y x*M := by
      gcongr
      · exact h.tilt hx hy hb
      · exact h.value hy
      · exact h.lap _ hx
    _ ≤ _ := by linarith [mul_nonneg (sq_nonneg M) hb]

theorem OpticalBounds.phase_pos (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b) :
    0 ≤ opticalPhase w b y x :=
  mul_nonneg (mul_nonneg (h.positive hx).le (h.positive hy).le)
    ((sq_nonneg _).trans (phase_floor hx hb y))

theorem OpticalBounds.ratio (hx : x ∈ D) (hy : y ∈ D) : w y / w x ≤ M^2 := by
  have hm := h.pos
  have hu := h.positive hx
  rw [div_le_iff₀ hu]
  exact (h.high _ hy).trans ((show M = M^2*(1/M) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left (h.low _ hx) (sq_nonneg _)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundGradient -/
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
theorem OpticalBounds.gradient_error (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b)
    (hc : b = 0 ∨ b = slack y) :
    ‖gradientSq (opticalPhase w b y) x - 4*w x^2 * opticalPhase w b y x‖ ≤
      9*M^3 * opticalPhase w b y x * (rayPhase b y x + b) := by
  have hm := h.pos
  have hp := (sq_nonneg _).trans (phase_floor hx hb y)
  have hu := h.phase_pos hx hy hb
  have hv := h.positive hx
  have he : (w y * rayPhase b y x)^2 =
      w y / w x * opticalPhase w b y x * rayPhase b y x := by
    unfold opticalPhase
    field_simp
  rw [optical_grad_defect h.smooth hc,he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_of_nonneg hp,Real.norm_of_nonneg hu,
    Real.norm_of_nonneg (div_nonneg (h.positive hy).le hv.le),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hh : M^2 ≤ M^3 := pow_le_pow_right₀ h.heavy (by decide)
  calc
    _ ≤ 4*opticalPhase w b y x*(2*M^3*(rayPhase b y x+b)) +
        M^2*opticalPhase w b y x*(rayPhase b y x+b)*M := by
      refine add_le_add (mul_le_mul_of_nonneg_left ((h.tilt hx hy hb).trans ?_) (by positivity)) ?_
      · gcongr
      · have hs := div_nonneg (h.positive hy).le hv.le
        gcongr
        · exact h.ratio hx hy
        · exact le_add_of_nonneg_right hb
        · exact h.energy _ hx
    _ = _ := by ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## OpticalBoundTransport -/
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

def scaledPhase (w : ℂ → ℝ) (t b : ℝ) (y x : ℂ) := opticalPhase w b y x / (4*t)

include h
theorem OpticalBounds.potential (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b) :
    rayPhase b y x ≤ 4*M^2*t * scaledPhase w t b y x :=
  (h.phase hx hy hb).trans_eq (by unfold scaledPhase; field_simp)

theorem OpticalBounds.transport_error (ht : 0 < t) (hx : x ∈ D) (hy : y ∈ D) (hb : 0 ≤ b)
    (hc : b = 0 ∨ b = slack y) :
    ‖((Δ (opticalPhase w b y)) x - 4*w x^2) / (4*t) -
      (gradientSq (opticalPhase w b y) x - 4*w x^2*opticalPhase w b y x) / (16*t^2)‖ ≤
      9*M^3/(4*t)*(rayPhase b y x+b)*(1+scaledPhase w t b y x) := by
  have hm := h.pos
  have hp := (sq_nonneg _).trans (phase_floor hx hb y)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 4*t),
    Real.norm_of_nonneg (by positivity : 0 ≤ 16*t^2)]
  calc
    _ ≤ 9*M^3*(rayPhase b y x+b)/(4*t) +
        9*M^3*opticalPhase w b y x*(rayPhase b y x+b)/(16*t^2) := by
      gcongr
      · refine (h.lap_error hx hy hb).trans ?_
        have hh : M^2 ≤ M^3 := pow_le_pow_right₀ h.heavy (by decide)
        gcongr
      · exact h.gradient_error hx hy hb hc
    _ = _ := by unfold scaledPhase; field_simp; ring

end DiskDet.Sobolev.DirichletHeat

end
end
