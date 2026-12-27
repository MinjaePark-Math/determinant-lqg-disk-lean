import DiskDet.ImageDiagonalFlat

/-! ## ImageDiagonalExpansion -/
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

theorem flatImage_integral (ht : 0 < t) :
    kernelDiagonal flatImage t =
      (1/4)/t + (-Real.sqrt π/4)/Real.sqrt t + imageTail t/(4*t) := by
  have hc : Continuous (halfGaussian t) := by unfold halfGaussian; fun_prop
  unfold kernelDiagonal
  simp_rw [flatImage_diagonal]
  rw [integral_const_mul,integral_sub (disk_int (continuous_const (y := (1:ℝ))))
    (disk_int (f := fun z => halfGaussian t (slack z)) (hc.comp slack_smooth.continuous)),setIntegral_const,smul_eq_mul,mul_one,
    show volume.real D = π by simp [Measure.real,D],slack_integral hc,halfGaussian_truncated ht]
  have h := Real.sq_sqrt ht.le
  field_simp
  nlinarith [congrArg (fun a => Real.sqrt π * a) h]

theorem flatImage_expansion :
    hasExpansion (kernelDiagonal flatImage) (1/4) (-Real.sqrt π/4) 0 (1/2) := by
  apply IsBigO.of_bound (2 * Real.sqrt π * Real.sqrt 2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [flatImage_integral hp,add_zero,add_sub_cancel_left,Real.norm_of_nonneg
    (div_nonneg (imageTail_nonneg t) (by positivity)),← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity)]
  refine (imageTail_le hp).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageDiagonalCorrection -/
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

theorem flatImage_constant {c : ℝ}
    (h : hasExpansion (kernelDiagonal flatImage) (1/4) (-Real.sqrt π/4) c (1/2)) :
    c = 0 :=
  h.unique_constant (by norm_num) flatImage_expansion

theorem flatImage_deficit :
    ¬ hasExpansion (kernelDiagonal flatImage) (1/4) (-Real.sqrt π/4) (1/6) (1/2) := by
  intro h
  exact (by norm_num : (1:ℝ)/6 ≠ 0) (flatImage_constant h)

theorem flatImage_correction {G : ℝ → ℂ → ℂ → ℝ} {c : ℝ} :
    hasExpansion (kernelDiagonal G) (1/4) (-Real.sqrt π/4) c (1/2) ↔
    (fun t => (∫ y in D, G t y y) - kernelDiagonal flatImage t - c) =O[𝓝[>] 0]
      (fun t : ℝ => t^(1/2:ℝ)) := by
  have hi := flatImage_expansion
  unfold hasExpansion at hi ⊢
  constructor
  · intro h
    refine (h.sub hi).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    unfold kernelDiagonal
    ring
  · intro h
    refine (h.add hi).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    unfold kernelDiagonal
    ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowPhase -/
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

variable {x y : ℂ} {b : ℝ}

def rayPhase (b : ℝ) (y x : ℂ) := ‖x-y‖^2 + b * slack x

theorem ray_smooth (b : ℝ) (y : ℂ) : ContDiff ℝ ∞ (rayPhase b y) :=
  (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)).add (contDiff_const.mul slack_smooth)

theorem ray_first (b : ℝ) (y v : ℂ) :
    direction (rayPhase b y) v = fun x => 2 * (⟪v,x-y⟫_ℝ - b * ⟪v,x⟫_ℝ) := by
  funext x
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have h₂ := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).const_sub (1:ℝ)).const_mul b
  change fderiv ℝ (fun z => ‖z-y‖^2 + b * (1-‖z‖^2)) x v = _
  erw [(h₁.add h₂).fderiv]
  simp [two_smul]
  ring

theorem ray_second (b : ℝ) (y v x : ℂ) :
    direction (direction (rayPhase b y) v) v x = 2 * (1-b) * ‖v‖^2 := by
  have h := (innerSL ℝ v).hasFDerivAt (x := x)
  have hd := ((h.sub_const ⟪v,y⟫_ℝ).sub (h.const_mul b)).const_mul 2
  rw [ray_first]
  simp_rw [inner_sub_right]
  unfold direction
  erw [hd.fderiv]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  ring

theorem ray_norm (v : ℂ) : ⟪(1:ℂ),v⟫_ℝ^2 + ⟪Complex.I,v⟫_ℝ^2 = ‖v‖^2 := by
  change (v * conj (1:ℂ)).re ^ 2 + (v * conj Complex.I).re ^ 2 = _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowGradient -/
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

variable {x y : ℂ} {b : ℝ}

theorem ray_gradient (h : b = 0 ∨ b = slack y) (x : ℂ) :
    direction (rayPhase b y) 1 x ^ 2 + direction (rayPhase b y) Complex.I x ^ 2 =
    4 * (1-b) * rayPhase b y x := by
  have hi : (direction (rayPhase b y) 1 x)^2 + (direction (rayPhase b y) Complex.I x)^2 =
      4 * ‖x-y-b • x‖^2 := by
    rw [← ray_norm]
    simp only [ray_first,inner_sub_right,real_inner_smul_right]
    ring
  rw [hi,rayPhase]
  rcases h with rfl | rfl
  · simp
  · simp only [slack,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring

def heatRay (t b : ℝ) (y x : ℂ) :=
  (1/(4*π*t)) * Real.exp (-(1/(4*t)) * rayPhase b y x)

theorem heatRay_smooth (t b : ℝ) (y : ℂ) : ContDiff ℝ ∞ (heatRay t b y) :=
  contDiff_const.mul (contDiff_const.mul (ray_smooth b y)).exp

theorem heatRay_first (t b : ℝ) (y v : ℂ) :
    direction (heatRay t b y) v =
      fun x => -(1/(4*t)) * heatRay t b y x * direction (rayPhase b y) v x := by
  funext x
  have h := (ray_smooth b y).differentiable (by simp) x
  have he := (((h.hasFDerivAt.const_mul (-(1/(4*t)))).exp).const_mul (1/(4*π*t))).fderiv
  unfold direction heatRay
  erw [he]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowLaplacian -/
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

variable {x y : ℂ} {b : ℝ}

theorem heatRay_second (t b : ℝ) (y v x : ℂ) :
    direction (direction (heatRay t b y) v) v x =
      heatRay t b y x * ((1/(4*t))^2 * direction (rayPhase b y) v x ^ 2 -
        (1/(4*t)) * (2*(1-b)*‖v‖^2)) := by
  have h₁ := (heatRay_smooth t b y).differentiable (by simp) x
  have h₂ := (direction_smooth (ray_smooth b y) v).differentiable (by simp) x
  have he := ((h₁.hasFDerivAt.const_mul (-(1/(4*t)))).mul h₂.hasFDerivAt).fderiv
  rw [heatRay_first]
  unfold direction
  erw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have ha := congrFun (heatRay_first t b y v) x
  have hb := ray_second b y v x
  unfold direction at ha hb ⊢
  rw [ha,hb]
  ring

def raySpeed (t b : ℝ) (y x : ℂ) :=
  heatRay t b y x * (rayPhase b y x / (4*t^2) - 1/t)

theorem heatRay_lap (ht : 0 < t) (h : b = 0 ∨ b = slack y) (x : ℂ) :
    (Δ (heatRay t b y)) x = (1-b) * raySpeed t b y x := by
  rw [lap_direction (heatRay_smooth t b y),heatRay_second,heatRay_second,
    norm_one,Complex.norm_I,raySpeed]
  have he := ray_gradient h x
  linear_combination (norm := (field_simp; ring)) heatRay t b y x * (1/(4*t))^2 * he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowSpeed -/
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

variable {x y : ℂ} {b : ℝ}

theorem heatRay_speed (ht : 0 < t) (b : ℝ) (y x : ℂ) :
    HasDerivAt (fun u => heatRay u b y x) (raySpeed t b y x) t := by
  have hd (c : ℝ) (hc : 0 < c) := (hasDerivAt_const t (1:ℝ)).div
    ((hasDerivAt_id' t).const_mul c) (by positivity : c*t ≠ 0)
  have h := (hd (4*π) (by positivity)).mul (((hd 4 (by norm_num)).neg.mul_const (rayPhase b y x)).exp)
  convert h using 1
  unfold raySpeed heatRay
  simp only [Pi.div_apply,Pi.neg_apply]
  field_simp
  ring

theorem flatImage_rays (t : ℝ) (y x : ℂ) :
    flatImage t y x = heatRay t 0 y x - heatRay t (slack y) y x := by
  have he (u : ℝ) : -(1/(4*t))*u = -(1/4)*u*t⁻¹ := by ring
  have hf (u v : ℝ) : -(1/(4*t))*(u+slack y*v) =
      -(1/4)*u*t⁻¹ + -(1/4*slack y*v*t⁻¹) := by ring
  unfold flatImage diskImage heatRay rayPhase imageFactor
  rw [norm_sub_rev x y,zero_mul,add_zero,he,hf,Real.exp_add]
  ring

theorem flatImage_speed (ht : 0 < t) (y x : ℂ) :
    HasDerivAt (fun u => flatImage u y x) (raySpeed t 0 y x - raySpeed t (slack y) y x) t := by
  simp_rw [flatImage_rays]
  exact (heatRay_speed ht 0 y x).sub (heatRay_speed ht (slack y) y x)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowResidual -/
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

variable {x y : ℂ} {b : ℝ}

theorem flatImage_lap (ht : 0 < t) (y x : ℂ) :
    (Δ (flatImage t y)) x =
      raySpeed t 0 y x - (1-slack y) * raySpeed t (slack y) y x := by
  have h (b : ℝ) : ContDiffAt ℝ 2 (heatRay t b y) x :=
    ((heatRay_smooth t b y).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have he : flatImage t y = heatRay t 0 y + (-1:ℝ) • heatRay t (slack y) y := by
    funext z
    rw [flatImage_rays,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  have hn : ContDiffAt ℝ 2 ((-1:ℝ) • heatRay t (slack y) y) x :=
    (contDiffAt_const (c := (-1:ℝ))).smul (h (slack y))
  rw [he,(h 0).laplacian_add hn,
    laplacian_smul (-1) (h (slack y)),heatRay_lap ht (Or.inl rfl),
    heatRay_lap ht (Or.inr rfl),smul_eq_mul]
  ring

theorem flatImage_residual (ht : t ∈ Ioo 0 T) (y x : ℂ) :
    kernelResidual T (fun _ => 0) flatImage t y x =
      -slack y * raySpeed t (slack y) y x := by
  have he : unweight (fun _ => 0) (flatImage t y) = flatImage t y := by
    funext z
    simp [unweight]
  rw [kernelResidual,kernelSpeed,if_pos ht,(flatImage_speed ht.1 y x).deriv,
    spatialPart,he,flatImage_lap ht.1,neg_zero,Real.exp_zero]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowDistance -/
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

variable {x y : ℂ} {b : ℝ}

theorem ray_separation (hx : x ∈ D) (hy : y ∈ D) :
    slack y ^ 2 ≤ 4 * rayPhase (slack y) y x := by
  have h := norm_sub_norm_le x y
  have h' := norm_sub_norm_le y x
  rw [norm_sub_rev y x] at h'
  have hd : (‖x‖-‖y‖)^2 ≤ ‖x-y‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,h⟩) 2
  have hu := slack_pos hy
  have hv : slack y ≤ 2*(1-‖x‖*‖y‖) := by
    rw [D,mem_ball_zero_iff] at hx
    unfold slack
    nlinarith [mul_le_mul_of_nonneg_right hx.le (norm_nonneg y)]
  refine (pow_le_pow_left₀ hu.le hv 2).trans ?_
  unfold rayPhase slack
  linarith

theorem ray_distance (hx : x ∈ D) (hy : y ∈ D) :
    ‖x-y‖^2 ≤ rayPhase (slack y) y x :=
  le_add_of_nonneg_right (mul_nonneg (slack_pos hy).le (slack_pos hx).le)

theorem ray_polynomial {u : ℝ} (hu : 0 ≤ u) :
    (u-1)^2 ≤ 4 * Real.exp u := by
  have h : |u-1| ≤ 2*Real.exp (u/2) := by
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp (u/2)]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
  norm_num

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowBound -/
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

variable {x y : ℂ} {b : ℝ}

theorem ray_decay {u d : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hd : d^2 ≤ 16*t*u) :
    (-d * (1/(4*π*t) * Real.exp (-u) * ((u-1)/t)))^2 ≤
      8/(π^2*t^3) * Real.exp (-(u/2)) := by
  have he : d^2 ≤ 32*t * Real.exp (u/2) := by
    refine hd.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u/2)) ht.le]
  calc
    _ = d^2 * (u-1)^2 * (Real.exp (-u)^2/(16*π^2*t^4)) := by field_simp; ring
    _ ≤ (32*t * Real.exp (u/2)) * (4 * Real.exp u) * (Real.exp (-u)^2/(16*π^2*t^4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul he (ray_polynomial hu) (sq_nonneg _)
        (by positivity)) (by positivity)
    _ = _ := by
      rw [sq (Real.exp _),← Real.exp_add]
      have hh : Real.exp (u/2) * Real.exp u * Real.exp (-u + -u) = Real.exp (-(u/2)) := by
        rw [← Real.exp_add,← Real.exp_add]
        congr 1
        ring
      rw [← hh]
      field_simp
      ring

theorem ray_bound (ht : t ∈ Ioo 0 T) (hx : x ∈ D) (hy : y ∈ D) :
    kernelResidual T (fun _ => 0) flatImage t y x ^ 2 ≤
      (8/(π^2*t^3) * halfGaussian (16*t) (slack y)) *
        Real.exp (-(1/(16*t))*‖x-y‖^2) := by
  let p := rayPhase (slack y) y x
  let u := p / (4*t)
  have hp := ht.1
  have h₁ : slack y ^ 2 ≤ 4*p := ray_separation hx hy
  have h₂ : ‖x-y‖^2 ≤ p := ray_distance hx hy
  have hu : 0 ≤ u := div_nonneg ((sq_nonneg _).trans h₂) (by positivity)
  have he : slack y ^ 2 ≤ 16*t*u := h₁.trans_eq (by unfold u; field_simp; ring)
  rw [flatImage_residual ht,raySpeed,heatRay,
    show -(1/(4*t))*rayPhase (slack y) y x = -u by unfold u p; ring,
    show rayPhase (slack y) y x / (4*t^2) - 1/t = (u-1)/t by unfold u p; field_simp]
  refine (ray_decay hp hu he).trans ?_
  rw [halfGaussian,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  unfold u
  field_simp
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowIntegrals -/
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

variable {x y : ℂ} {b : ℝ}

theorem image_slices (s : ℝ) : ContDiff ℝ ∞ (Function.uncurry (flatImage s)) :=
  image_smooth contDiff_const contDiff_const s

theorem image_joint (s : ℝ) (hs : s ∈ Ioo 0 T) (y x : ℂ) :
    ContDiffAt ℝ 1 (spaceTime flatImage) (s,y,x) :=
  (image_regular (a := fun _ => 1/4) (q := fun _ => 1) contDiff_const contDiff_const hs.1 y x
    ).of_le (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))

theorem image_source (T t : ℝ) :
    Continuous (Function.uncurry (kernelResidual T (fun _ => 0) flatImage t)) :=
  residual_cont contDiff_const image_slices image_joint t

theorem shifted_gaussian (ht : 0 < t) (y : ℂ) :
    (∫ x : ℂ, Real.exp (-(1/(16*t))*‖x-y‖^2)) = 16*π*t := by
  simp_rw [sub_eq_neg_add]
  rw [integral_add_left_eq_self (μ := volume)
    (fun z : ℂ => Real.exp (-(1/(16*t))*‖z‖^2)) (-y),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),Complex.finrank_real_complex]
  norm_num
  field_simp

theorem shifted_int (ht : 0 < t) (y : ℂ) :
    Integrable (fun x : ℂ => Real.exp (-(1/(16*t))*‖x-y‖^2)) := by
  by_contra hn
  have he := shifted_gaussian ht y
  rw [integral_undef hn] at he
  exact (show 0 < 16*π*t by positivity).ne he

theorem image_source_inner (ht : t ∈ Ioo 0 T) (hy : y ∈ D) :
    (∫ x in D, kernelResidual T (fun _ => 0) flatImage t y x ^ 2) ≤
      (8/(π^2*t^3) * halfGaussian (16*t) (slack y)) * (16*π*t) := by
  let c := 8/(π^2*t^3) * halfGaussian (16*t) (slack y)
  have hp := ht.1
  have he := (shifted_int hp y).const_mul c
  rw [← shifted_gaussian hp y,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := D) he (ae_of_all _ fun _ => ?_))
  · exact setIntegral_mono_on (disk_int ((column_cont (image_source T t) y).pow 2))
      he.integrableOn measurableSet_ball (fun _ hx => ray_bound ht hx hy)
  · simp only [Pi.zero_apply,halfGaussian]
    positivity

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## ImageFlowSize -/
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

variable {x y : ℂ} {b : ℝ}

theorem image_source_total (ht : t ∈ Ioo 0 T) :
    residualSize T (fun _ => 0) flatImage t ≤
      8/(π^2*t^3) * (π * (Real.sqrt π * Real.sqrt (16*t))) * (16*π*t) := by
  have hp := ht.1
  have hc : Continuous (halfGaussian (16*t)) := by unfold halfGaussian; fun_prop
  have he : (∫ y in D, halfGaussian (16*t) (slack y)) ≤ π * (Real.sqrt π * Real.sqrt (16*t)) := by
    rw [slack_integral hc,halfGaussian_truncated (by positivity)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (imageTail_nonneg _)) Real.pi_pos.le
  have hs : Continuous (fun y => ∫ x in D, kernelResidual T (fun _ => 0) flatImage t y x ^ 2) :=
    integral_column_cont (F := fun y x => kernelResidual T (fun _ => 0) flatImage t y x ^ 2)
      ((image_source T t).pow 2) measurableSet_ball (Subset.refl _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8/(π^2*t^3)))
    (by positivity : 0 ≤ 16*π*t))
  rw [← integral_const_mul,← integral_mul_const]
  exact setIntegral_mono_on (disk_int hs) (disk_int
    ((continuous_const.mul (hc.comp slack_smooth.continuous)).mul continuous_const))
    measurableSet_ball (fun _ hy => image_source_inner ht hy)

theorem image_source_scaled (hs : 0 < s) (ht : s^4 < T) :
    (4*s^3)^2 * residualSize T (fun _ => 0) flatImage (s^4) ≤
      8192 * Real.sqrt π := by
  refine (mul_le_mul_of_nonneg_left (image_source_total ⟨by positivity,ht⟩) (sq_nonneg _)).trans_eq ?_
  rw [show (16:ℝ)*s^4 = (4*s^2)^2 by ring,Real.sqrt_sq (by positivity)]
  field_simp
  norm_num

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeWeight -/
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

theorem quartic_derivative {a r : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f (r-4*s^3*a*f s) s) :
    HasDerivAt (fun u => Real.exp (-(t^4-u^4)*a) * f u)
      (Real.exp (-(t^4-s^4)*a) * r) s := by
  have he := (((((hasDerivAt_id' s).pow 4).const_sub (t^4)).neg.mul_const a).exp.mul hf)
  convert he using 1
  norm_num
  ring

theorem quartic_gap (hs : s ∈ Ioo 0 t) :
    t^3 * (t-s) ≤ t^4-s^4 := by
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1.le hs.2.le 3) hs.1.le
  linarith

include hσ in
theorem quartic_weight (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hs : s ∈ Ioo 0 t) (S : Finset ℕ) (r : ℕ → ℝ) (hr : ∑ i ∈ S, (r i)^2 ≤ K) :
    |∑ i ∈ S, Real.exp (-(t^4-s^4)*minMax σ i) * r i| ≤
      (Real.sqrt C * Real.sqrt K / Real.sqrt (t^3)) / Real.sqrt (t-s) := by
  have ht := hs.1.trans hs.2
  have hd := sub_pos.mpr hs.2
  have he : 0 < t^3*(t-s) := by positivity
  refine (duhamel_weight hσ hC h (he.trans_le (quartic_gap hs)) S r hr).trans ?_
  rw [← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    ((Real.sqrt_mul (by positivity : 0 ≤ t^3) _).symm.le.trans (Real.sqrt_le_sqrt (quartic_gap hs)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimePartial -/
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

variable {a : ℕ → ℝ → ℝ} {b : ℕ → ℝ}

include hσ in
theorem quartic_partial (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (S : Finset ℕ) (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → ℝ, (∀ i, HasDerivAt (a i) (r i - 4*s^3*minMax σ i * a i s) s) ∧
      ∑ i ∈ S, (r i)^2 ≤ K) :
    |∑ i ∈ S, (a i t - Real.exp (-(t^4) * minMax σ i) * b i)| ≤
      2*(Real.sqrt C * Real.sqrt K / Real.sqrt (t^3))*Real.sqrt t := by
  let F := fun i u => Real.exp (-(t^4-u^4)*minMax σ i) * a i u
  have h₀ : Tendsto (fun u => ∑ i ∈ S, F i u) (𝓝[>] 0)
      (𝓝 (∑ i ∈ S, Real.exp (-(t^4)*minMax σ i) * b i)) := by
    apply tendsto_finset_sum
    intro i _
    have hf : Continuous (fun s => Real.exp (-(t^4-s^4)*minMax σ i)) := by fun_prop
    simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),sub_zero] using
      ((hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.mul (hb i))
  have h₁ : ContinuousOn (fun u => ∑ i ∈ S, F i u) (Ioc 0 t) :=
    continuousOn_finset_sum _ fun i _ => ContinuousOn.mul (by fun_prop) (hc i)
  have h₂ : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt (fun u => ∑ i ∈ S, F i u) d s ∧
      |d| ≤ (Real.sqrt C * Real.sqrt K / Real.sqrt (t^3)) / Real.sqrt (t-s) := by
    intro s hs
    obtain ⟨r,hr,hk⟩ := hd s hs
    exact ⟨_,HasDerivAt.fun_sum (A := F) (fun i _ => quartic_derivative (t := t) (hr i)),
      quartic_weight hσ hC h hs S r hk⟩
  rw [Finset.sum_sub_distrib]
  simpa only [F,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul] using sqrt_control ht h₀ h₁ h₂


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeRows -/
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

include hσ in
theorem quartic_rows (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - (4*s^3*minMax σ i) • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K)
    (S : Finset ℕ) :
    ∑ i ∈ S, ‖a i t - Real.exp (-(t^4)*minMax σ i) • b i‖ ≤
      2*(Real.sqrt C * Real.sqrt K / Real.sqrt (t^3))*Real.sqrt t := by
  choose v hv he using fun i => norming_vector (a i t - Real.exp (-(t^4)*minMax σ i) • b i)
  have hh := quartic_partial hσ ht hC h S (a := fun i u => ⟪v i,a i u⟫_ℝ)
    (b := fun i => ⟪v i,b i⟫_ℝ) (fun i => tendsto_const_nhds.inner (hb i))
    (fun i => continuousOn_const.inner (hc i)) (K := K) (fun s hs => by
      obtain ⟨r,hr,hk⟩ := hd s hs
      refine ⟨fun i => ⟪v i,r i⟫_ℝ,fun i => ?_,(row_residual r v hv S).trans (hk S)⟩
      simpa only [inner_zero_left,add_zero,inner_sub_right,real_inner_smul_right] using
        (hasDerivAt_const s (v i)).inner ℝ (hr i))
  simp only [inner_sub_right,real_inner_smul_right] at he
  simp_rw [he] at hh
  exact (le_abs_self _).trans hh


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeTrace -/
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

variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))


theorem quartic_local (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (probeMode hσ hq i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - (4*s^3*minMax σ i) • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K) :
    Summable (fun i => ‖a i t‖) ∧
      |rowTrace hσ (fun i => a i t) - localHeat hσ q (t^4)| ≤
        2*(Real.sqrt C * Real.sqrt K) / t := by

  let A := fun i (_ : ℝ) => a i t
  have ht' : 0 < t^4 := by positivity
  have hs := quartic_rows hσ ht hC h hb hc hd
  have he : Summable (fun i => ‖rowError σ A (probeMode hσ hq) (t^4) i‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hs
  have hk := le_of_tendsto he.hasSum (Eventually.of_forall hs)
  obtain ⟨_,hM⟩ := probeMode_bound hσ hq
  refine ⟨rows_summable hσ (a := A) (t := t^4) ht' hM he,((rowTrace_error hσ (a := A) (t := t^4) he
    (probeMode_total hσ hq ht')).trans hk).trans_eq ?_⟩
  have hh : Real.sqrt (t^3) = t * Real.sqrt t := by
    rw [show t^3 = t^2*t by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
  rw [hh]
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeExistence -/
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
theorem quartic_factor {a : ℝ → Plain} {r : Plain} {b : ℝ}
    (h : HasDerivAt a (r - (4*s^3*b) • a s) s) :
    HasDerivAt (fun t => Real.exp (b*t^4) • a t) (Real.exp (b*s^4) • r) s := by
  have he := ((((hasDerivAt_id' s).pow 4).const_mul b).exp).smul h
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one] at he
  rw [show b*(4*s^3) = 4*s^3*b by ring] at he
  simp only [smul_sub,mul_smul] at he
  convert he using 1
  abel

theorem quartic_existence {a r : ℝ → Plain} {b : ℝ} (hb : 0 ≤ b) (ht : 0 < T)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt a (r s - (4*s^3*b) • a s) s)
    (hk : ∀ s ∈ Ioo 0 T, ‖r s‖^2 ≤ K) :
    ∃ u, Tendsto a (𝓝[>] 0) (𝓝 u) := by
  let M : NNReal := ⟨Real.exp (b*T^4) * Real.sqrt K,by positivity⟩
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) := quartic_factor (hd s hs)
  have hl : LipschitzOnWith M (fun t => Real.exp (b*t^4) • a t) (Ioo 0 T) := by
    apply (convex_Ioo (0:ℝ) T).lipschitzOnWith_of_nnnorm_deriv_le
      (fun s hs => (he s hs).differentiableAt)
    intro s hs
    rw [(he s hs).deriv]
    change ‖Real.exp (b*s^4) • r s‖ ≤ Real.exp (b*T^4) * Real.sqrt K
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 4) hb))
      (Real.le_sqrt_of_sq_le (hk s hs)) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨v,hv⟩ := row_endpoint ht hl.uniformContinuousOn
  have hc : Continuous (fun s => Real.exp (b*s^4)) := by fun_prop
  have h₁ := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).inv₀
    (Real.exp_pos _).ne'
  refine ⟨v,?_⟩
  simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,Real.exp_zero,inv_one,one_smul,inv_smul_smul₀ (Real.exp_pos _).ne']
    using h₁.smul hv


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeImage -/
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

def imageRow (i : ℕ) (s : ℝ) := kernelRow flat_cont (image_slices (s^4)).continuous i

def imageForce (i : ℕ) (s : ℝ) :=
  (4*s^3) • kernelRow flat_cont (image_source 1 (s^4)) i

theorem quartic_time (hs : s ∈ Ioo (0:ℝ) 1) : s^4 ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hs.1 _,pow_lt_one₀ hs.1.le hs.2 (by decide)⟩

theorem imageRow_derivative (hs : s ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    HasDerivAt (imageRow i)
      (imageForce i s - (4*s^3*minMax flat i) • imageRow i s) s := by
  have h := row_equation (σ := fun _ => 0) contDiff_const image_slices image_joint
    (fun _ _ y _ hx => image_boundary _ _ _ y hx) (quartic_time hs) i
  have hd : HasDerivAt (fun x : ℝ => x^4) (4*s^3) s := by
    simpa using (hasDerivAt_id' s).pow 4
  have he := h.scomp (h := fun x : ℝ => x^4) s hd
  rw [smul_sub,← mul_smul] at he
  exact he

theorem imageForce_bound (hs : s ∈ Ioo (0:ℝ) 1) (S : Finset ℕ) :
    ∑ i ∈ S, ‖imageForce i s‖^2 ≤ 8192 * Real.sqrt π := by
  have hp := hs.1
  simp only [imageForce,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*s^3),
    mul_pow,← Finset.mul_sum]
  rw [← mul_pow]
  exact (mul_le_mul_of_nonneg_left (kernelRow_bessel flat_cont (image_source 1 (s^4)) S)
    (sq_nonneg _)).trans (image_source_scaled hp (quartic_time hs).2)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeInitial -/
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

theorem image_moment_flat : initialMoments flatImage (fun _ => 1) :=
  image_moments contDiff_const contDiff_const (fun _ _ => by norm_num)

theorem quartic_zero : Tendsto (fun s : ℝ => s^4) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 4)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show 0 < x from hx) 4

theorem image_initial (i : ℕ) :
    Tendsto (imageRow i) (𝓝[>] 0)
      (𝓝 (probeMode flat_cont (q := fun _ => 1) continuousOn_const i)) := by
  have hk (s : ℝ) (hs : s ∈ Ioo 0 1) : ‖imageForce i s‖^2 ≤ 8192 * Real.sqrt π := by
    simpa only [Finset.sum_singleton] using imageForce_bound hs {i}
  obtain ⟨u,hu⟩ := quartic_existence (a := imageRow i) (r := imageForce i)
    (minMax_pos flat_cont i).le zero_lt_one (fun _ h => imageRow_derivative h i) hk
  have he : u ∈ diskSpace flat_cont := by
    apply (show IsClosed (diskSpace flat_cont : Set Plain) from
      Submodule.isClosed_topologicalClosure _).mem_of_tendsto hu
    exact Eventually.of_forall fun s => (disk_support flat_cont _).mpr
      (kernelRow_supported flat_cont (image_slices (s^4)).continuous i)
  have hi : u = probeMode flat_cont (q := fun _ => 1) continuousOn_const i := by
    apply initial_unique flat_cont he (initial_probe flat_cont continuousOn_const i)
    intro f
    exact tendsto_nhds_unique (hu.inner tendsto_const_nhds)
      ((initial_weak flat_cont continuousOn_const (fun s => (image_slices s).continuous)
        image_moment_flat f i).comp quartic_zero)
  rwa [← hi]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## QuarticTimeComparison -/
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

def imageConstant := 2*(Real.sqrt (1/4) * Real.sqrt (8192 * Real.sqrt π))

theorem image_compare_quartic (hs : s ∈ Ioo (0:ℝ) 1) :
    |kernelDiagonal flatImage (s^4) - heat flat (s^4)| ≤ imageConstant/s := by
  have h : ∀ t, 0 < t → heat flat t ≤ (1/4)/t := fun t ht =>
    (flat_heat_upper ht).trans_eq (by ring)
  have hc (i : ℕ) : ContinuousOn (imageRow i) (Ioc 0 s) := fun u hu =>
    (imageRow_derivative ⟨hu.1,hu.2.trans_lt hs.2⟩ i).continuousAt.continuousWithinAt
  obtain ⟨ha,he⟩ := quartic_local flat_cont (q := fun _ => 1) continuousOn_const hs.1
    (by norm_num : (0:ℝ) < 1/4) h image_initial hc (K := 8192 * Real.sqrt π)
    (fun u hu => by
      have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans hs.2⟩
      exact ⟨fun i => imageForce i u,imageRow_derivative ht,imageForce_bound ht⟩)
  have hl : localHeat flat_cont (fun _ => 1) (s^4) = heat flat (s^4) := by
    simp only [localHeat,one_mul,diagonal_integral flat_cont (quartic_time hs).1]
  have hi : rowTrace flat_cont (fun i => imageRow i s) = kernelDiagonal flatImage (s^4) :=
    kernel_trace_integral flat_cont (image_slices (s^4)).continuous ha
  rwa [hi,hl] at he

theorem image_compare (ht : t ∈ Ioo (0:ℝ) 1) :
    |kernelDiagonal flatImage t - heat flat t| ≤ imageConstant/Real.sqrt (Real.sqrt t) := by
  have hp := ht.1
  have hh {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : Real.sqrt x < 1 := by
    nlinarith [Real.sq_sqrt hx]
  have hs : Real.sqrt (Real.sqrt t) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,hh (by positivity) (hh hp.le ht.2)⟩
  have hi := image_compare_quartic hs
  rwa [show (Real.sqrt (Real.sqrt t))^4 = t by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hp.le]] at hi

end DiskDet.Sobolev.DirichletHeat

end
end
