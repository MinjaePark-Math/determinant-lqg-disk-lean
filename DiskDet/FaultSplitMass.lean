import DiskDet.RadiusFamilyCompact

/-! ## RadiusFamilyPath -/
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

def polarProbe (q : ℂ → ℝ) (z : ℂ) (r : ℝ) := q (r • z)

def polarWeight (q : ℂ → ℝ) (i : ℝ × ℂ) :=
  polarProbe (diskDensity (line flat q i.1)) i.2

def polarDerivative (q : ℂ → ℝ) (z : ℂ) := fderiv ℝ q z z

include hq
theorem polar_probe_joint :
    ContDiff ℝ ∞ (Function.uncurry (fun i : ℝ × ℂ => polarProbe q i.2)) :=
  hq.comp (contDiff_snd.smul contDiff_fst.snd)

theorem polar_weight_joint : ContDiff ℝ ∞ (Function.uncurry (polarWeight q)) := by
  unfold Function.uncurry polarWeight polarProbe diskDensity line flat
  fun_prop

theorem polar_derivative (z : ℂ) : deriv (polarProbe q z) 1 = polarDerivative q z := by
  have e := (hasDerivAt_id' (1:ℝ)).smul_const z
  have he := (hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 1 e
  simpa [Function.comp_def,polarProbe,polarDerivative] using he.deriv

theorem polar_derivative_cont : Continuous (polarDerivative q) :=
  (hq.continuous_fderiv (by simp)).clm_apply continuous_id

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusFamilyLeading -/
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

def polarSample (σ q : ℂ → ℝ) (t : ℝ) (z : ℂ) :=
  radiusSample (polarProbe q z * polarProbe (diskDensity σ) z)
    (polarProbe (diskDensity σ) z) t

def polarLeading (σ q : ℂ → ℝ) (t : ℝ) (z : ℂ) :=
  (Real.sqrt π * Real.sqrt t/2)*edgeProbe σ q z - t*polarDerivative q z/2

include hq
theorem polar_leading (σ : ℂ → ℝ) (t : ℝ) (z : ℂ) :
    radiusLeading (polarProbe q z) (polarProbe (diskDensity σ) z) t = polarLeading σ q t z := by
  have h := metricRoot_pos σ z
  rw [radiusLeading,polar_derivative hq,polarLeading]
  simp only [polarProbe,one_smul]
  rw [Real.sqrt_div' _ (density_positive σ z).le,edgeProbe,density_square,Real.sqrt_sq h.le]
  field_simp

theorem polar_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, ∀ θ : ℝ,
      ‖(∫ r in Ioo 0 1, polarSample (line flat q u) q t (circleMap 0 1 θ) r) -
        polarLeading (line flat q u) q t (circleMap 0 1 θ)‖ ≤ C*(t * Real.sqrt t) := by
  obtain ⟨C,hC⟩ := compact_radius_estimate (polar_probe_joint hq) (polar_weight_joint hq)
    (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1))
    ((nonempty_Icc.mpr zero_le_one).prod (nonempty_closedBall.mpr zero_le_one))
    (fun _ _ _ _ => density_positive _ _)
  refine ⟨C,fun u hu t ht θ => ?_⟩
  rw [← polar_leading hq]
  exact hC (u,circleMap 0 1 θ) ⟨hu,by simp [norm_circleMap_zero]⟩ t ht

include hσ in
theorem polar_leading_cont (t : ℝ) : Continuous (polarLeading σ q t) :=
  (continuous_const.mul (edge_continuous hq hσ)).sub
    ((continuous_const.mul (polar_derivative_cont hq)).div_const 2)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusCircleBox -/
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

def polarBox (σ q : ℂ → ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  polarSample σ q t (circleMap 0 1 p.2) p.1

theorem polar_point (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 • circleMap 0 1 p.2 := by
  rw [Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin,
    ← Complex.exp_mul_I,circleMap]
  simp [Complex.real_smul]

theorem polar_eval (σ q : ℂ → ℝ) (t : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 * (integratedProbe σ q (Complex.polarCoord.symm p) *
      stripProfile (diskDensity σ (Complex.polarCoord.symm p)) t
        (slack (Complex.polarCoord.symm p))) = polarSample σ q t (circleMap 0 1 p.2) p.1 := by
  rw [slack,Complex.norm_polarCoord_symm,abs_of_pos hp,polar_point]
  unfold polarSample radiusSample radiusKernel integratedProbe polarProbe stripProfile
  rw [Pi.mul_apply]
  ring_nf

theorem polar_box (σ q : ℂ → ℝ) (t : ℝ) :
    skinMass σ q t =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, polarBox σ q t p := by
  let S := (Iio (1:ℝ) ×ˢ (univ : Set ℝ))
  have hm : MeasurableSet S := measurableSet_Iio.prod MeasurableSet.univ
  rw [skinMass,← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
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
  · simp only [polarBox,indicator_of_mem (hw.mpr h),indicator_of_mem (hv.mpr h),smul_eq_mul,
      polar_eval _ _ _ _ hpos]
  · simp only [indicator_of_notMem (mt hw.mp h),indicator_of_notMem (mt hv.mp h),smul_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusCircleFubini -/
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

include hq hσ
theorem polarBox_cont (t : ℝ) : Continuous (polarBox σ q t) := by
  have hd := (density_regular hσ).continuous
  have hc := hq.continuous
  unfold polarBox polarSample radiusSample radiusKernel polarProbe
  simp only [Pi.mul_apply]
  fun_prop

theorem polar_integrable (t : ℝ) : Integrable (polarBox σ q t)
    ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
  rw [Measure.prod_restrict]
  exact ((polarBox_cont hq hσ t).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem polar_fubini (t : ℝ) :
    skinMass σ q t = ∫ θ in Ioo (-π) π, ∫ r in Ioo (0:ℝ) 1,
      polarBox σ q t (r,θ) := by
  rw [polar_box,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ (polar_integrable hq hσ t)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusCircleLeading -/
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

theorem angle_integrable {g : ℂ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun θ => g (circleMap 0 1 θ)) (Ioo (-π) π) :=
  ((hg.comp (by fun_prop : Continuous (circleMap 0 1))).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

include hq hσ in
theorem polar_leading_angle (t : ℝ) :
    (∫ θ in Ioo (-π) π, polarLeading σ q t (circleMap 0 1 θ)) =
      skinCoefficient σ q * Real.sqrt t - π*t*fluxMean q := by
  have he := angle_integrable (edge_continuous hq hσ)
  have hd := angle_integrable (polar_derivative_cont hq)
  unfold polarLeading
  simp_rw [show ∀ z, t*polarDerivative q z/2 = (t/2)*polarDerivative q z by intro;ring]
  rw [integral_sub (he.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul,
    surface_angle,surface_angle,show boundaryMean (polarDerivative q) = fluxMean q from rfl,
    skinCoefficient]
  ring

include hq in
theorem disk_line_smooth (r : ℝ) : ContDiff ℝ ∞ (line flat q r) :=
  family_smooth (optical_line hq (σ := flat) contDiff_const) r

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusCircleUniform -/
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

include hq
theorem skin_path_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      ‖skinMass (line flat q u) q t -
        (skinCoefficient (line flat q u) q * Real.sqrt t - π*t*fluxMean q)‖ ≤
        C*(t*Real.sqrt t) := by
  obtain ⟨C,hC⟩ := polar_uniform hq
  refine ⟨C*(2*π),fun u hu t ht => ?_⟩
  have hs := disk_line_smooth hq u
  have hi := angle_integrable (polar_leading_cont hq hs t)
  have hj : IntegrableOn (fun θ => ∫ r in Ioo (0:ℝ) 1, polarBox (line flat q u) q t (r,θ))
      (Ioo (-π) π) := (polar_integrable hq hs t).integral_prod_right
  rw [← polar_leading_angle hq hs,polar_fubini hq hs,← integral_sub hj hi]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    (fun θ _ => hC u hu t ht θ)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RadiusCircleDiagonal -/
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

def diagonalModel (σ q : ℂ → ℝ) (t : ℝ) :=
  averageArea (integratedProbe σ q)/t + rimTerm (edgeProbe σ q)/Real.sqrt t + fluxMean q/4

include hq hσ in
theorem diagonal_remainder (ht : 0 < t) :
    kernelDiagonal (diskImage (inverseWidth σ) q) t - diagonalModel σ q t =
      -(skinMass σ q t - (skinCoefficient σ q * Real.sqrt t - π*t*fluxMean q))/(4*π*t) := by
  rw [optical_diagonal_formula hq hσ,diagonalModel,
    show rimTerm (edgeProbe σ q) / Real.sqrt t =
      -(skinCoefficient σ q * Real.sqrt t/(4*π*t)) by rw [skin_identity _ _ ht,neg_neg]]
  field_simp
  ring

include hq in
theorem diagonal_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      ‖kernelDiagonal (diskImage (inverseWidth (line flat q u)) q) t -
        diagonalModel (line flat q u) q t‖ ≤ C*Real.sqrt t := by
  obtain ⟨C,hC⟩ := skin_path_uniform hq
  refine ⟨C/(4*π),fun u hu t ht => ?_⟩
  have hp := ht.1
  rw [diagonal_remainder hq (disk_line_smooth hq u) hp,norm_div,norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*t)]
  refine (div_le_div_of_nonneg_right (hC u hu t ht) (by positivity : 0 ≤ 4*π*t)).trans_eq ?_
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassSwap -/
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

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [T2Space E] {μ : Measure E} [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] {S K : Set E} {G : ℝ → E → ℝ}

theorem path_fubini (hk : IsCompact K) (hs : S ⊆ K)
    (hG : Continuous (Function.uncurry G)) :
    IntegrableOn (fun r => ∫ z in S, G r z ∂μ) (Ioc (0:ℝ) 1) ∧
      (∫ r in Ioc (0:ℝ) 1, ∫ z in S, G r z ∂μ) =
       ∫ z in S, (∫ r in Ioc (0:ℝ) 1, G r z) ∂μ := by
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (0:ℝ) 1)).prod
      (μ.restrict S)) := by
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod hk)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self hs)
  exact ⟨hi.integral_prod_left, integral_integral_swap (f := G) hi⟩

theorem path_exponential (c : ℝ) :
    (∫ r in Ioc (0:ℝ) 1, c * Real.exp (r*c)) = Real.exp c - 1 := by
  have h (r : ℝ) (_ : r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => Real.exp (x*c)) (c * Real.exp (r*c)) r := by
    simpa [mul_comm] using ((hasDerivAt_id' r).mul_const c).exp
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassArea -/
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

theorem area_weight_integral (q : ℂ → ℝ) (z : ℂ) :
    (∫ r in Ioc (0:ℝ) 1, integratedProbe (line flat q r) q z) =
      (diskDensity q z - 1)/2 := by
  unfold integratedProbe diskDensity line flat
  have h := path_exponential (2*q z)
  simp only [zero_add,show ∀ r, 2*(r*q z) = r*(2*q z) by intro;ring]
  rw [integral_const_mul]
  rw [integral_const_mul] at h
  linarith

include hq in
theorem area_path_exact :
    IntegrableOn (fun r => averageArea (integratedProbe (line flat q r) q)) (Ioc (0:ℝ) 1) ∧
    (∫ r in Ioc (0:ℝ) 1, averageArea (integratedProbe (line flat q r) q)) = areaChange q := by
  have h : Continuous (Function.uncurry (fun r => integratedProbe (line flat q r) q)) := by
    have hc := hq.continuous
    unfold Function.uncurry integratedProbe diskDensity line flat
    fun_prop
  obtain ⟨hi,he⟩ := path_fubini (μ := volume) (isCompact_closedBall (0:ℂ) 1)
    (show D ⊆ closedBall (0:ℂ) 1 from ball_subset_closedBall) h
  refine ⟨hi.integrable.div_const _,?_⟩
  unfold averageArea
  rw [integral_div,he]
  simp_rw [area_weight_integral]
  rw [integral_div,integral_sub (disk_int (density_regular hq).continuous)
    (disk_int continuous_const),setIntegral_const,smul_eq_mul,mul_one,
    show volume.real D = π by simp [Measure.real,D],areaChange,diskArea]
  unfold diskDensity
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassEdge -/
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

def pathEdge (q : ℂ → ℝ) (r θ : ℝ) := edgeProbe (line flat q r) q (circleMap 0 1 θ)

theorem edge_weight_integral (q : ℂ → ℝ) (θ : ℝ) :
    (∫ r in Ioc (0:ℝ) 1, pathEdge q r θ) =
      Real.exp (q (circleMap 0 1 θ)) - 1 := by
  simpa [pathEdge,edgeProbe,metricRoot,line,flat] using path_exponential (q (circleMap 0 1 θ))

theorem edge_weight_angle (q : ℂ → ℝ) (r : ℝ) :
    rimTerm (edgeProbe (line flat q r) q) =
      (-Real.sqrt π / 4 / (2*π)) * (∫ θ in Ioo (-π) π, pathEdge q r θ) := by
  unfold pathEdge rimTerm
  rw [surface_angle,← mul_assoc,div_mul_cancel₀ _ (by positivity : 2*π ≠ 0)]

include hq in
theorem edge_weight_total :
    (∫ θ in Ioo (-π) π, ∫ r in Ioc (0:ℝ) 1, pathEdge q r θ) =
      diskLength q - 2*π := by
  simp_rw [edge_weight_integral]
  rw [integral_sub (angle_integrable hq.continuous.rexp)
    (integrableOn_const (by simp)),setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),diskLength,
    ← surface_angle (fun z => Real.exp (q z))]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassLength -/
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

theorem path_length_scale (q : ℂ → ℝ) :
    (-Real.sqrt π/4/(2*π)) * (diskLength q - 2*π) = lengthChange q := by
  unfold lengthChange
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

include hq
theorem length_path_exact :
    IntegrableOn (fun r => rimTerm (edgeProbe (line flat q r) q)) (Ioc (0:ℝ) 1) ∧
    (∫ r in Ioc (0:ℝ) 1, rimTerm (edgeProbe (line flat q r) q)) = lengthChange q := by
  have h : Continuous (Function.uncurry (pathEdge q)) := by
    have hc := hq.continuous
    unfold Function.uncurry pathEdge edgeProbe metricRoot line flat
    fun_prop
  obtain ⟨hi,he⟩ := path_fubini (μ := volume) isCompact_Icc
    (show Ioo (-π) π ⊆ Icc (-π) π from Ioo_subset_Icc_self) h
  simp_rw [edge_weight_angle]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,edge_weight_total hq,path_length_scale]

theorem model_path_integrable (t : ℝ) :
    IntegrableOn (fun r => diagonalModel (line flat q r) q t) (Ioc (0:ℝ) 1) := by
  have ha := (area_path_exact hq).1.integrable.div_const t
  have hb := (length_path_exact hq).1.integrable.div_const (Real.sqrt t)
  have hc : IntegrableOn (fun _ : ℝ => fluxMean q/4) (Ioc 0 1) := integrableOn_const (by simp)
  have hi := (ha.add hb).add hc.integrable
  exact hi

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassModel -/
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

def pathDiagonal (q : ℂ → ℝ) (r t : ℝ) :=
  kernelDiagonal (diskImage (inverseWidth (line flat q r)) q) t

include hq
theorem path_model (t : ℝ) :
    (∫ r in Ioc (0:ℝ) 1, diagonalModel (line flat q r) q t) =
      areaChange q/t + lengthChange q/Real.sqrt t + fluxMean q/4 := by
  have ha := (area_path_exact hq).1.integrable.div_const t
  have hb := (length_path_exact hq).1.integrable.div_const (Real.sqrt t)
  have hc : IntegrableOn (fun _ : ℝ => fluxMean q/4) (Ioc 0 1) := integrableOn_const (by simp)
  have he : Integrable (fun r => averageArea (integratedProbe (line flat q r) q)/t +
      rimTerm (edgeProbe (line flat q r) q)/Real.sqrt t) (volume.restrict (Ioc (0:ℝ) 1)) :=
    ha.add hb
  unfold diagonalModel
  rw [integral_add he hc.integrable,integral_add ha hb,integral_div,integral_div,
    (area_path_exact hq).2,(length_path_exact hq).2,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]

theorem path_diagonal_int (t : ℝ) : IntegrableOn (fun r => pathDiagonal q r t) (Ioc (0:ℝ) 1) := by
  have h : Continuous (Function.uncurry (fun r z =>
      diskImage (inverseWidth (line flat q r)) q t z z)) := by
    have hc := hq.continuous
    unfold Function.uncurry diskImage inverseWidth imageFactor line slack flat
    fun_prop
  exact (path_fubini (μ := volume) (isCompact_closedBall (0:ℂ) 1)
    (show D ⊆ closedBall (0:ℂ) 1 from ball_subset_closedBall) h).1

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassDiagonal -/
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

def pathMass (q : ℂ → ℝ) (t : ℝ) :=
  ∫ r in Ioc (0:ℝ) 1, pathDiagonal q r t

def pathCorrection (q : ℂ → ℝ) (t : ℝ) :=
  ∫ r in Ioc (0:ℝ) 1, firstCorrection (line flat q r) q t

include hq
theorem path_mass_expansion :
    hasExpansion (pathMass q) (areaChange q) (lengthChange q) (fluxMean q/4) (1/2) := by
  obtain ⟨C,hC⟩ := diagonal_uniform hq
  apply IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [pathMass,← path_model hq,← integral_sub (path_diagonal_int hq t).integrable
    (model_path_integrable hq t).integrable,← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (norm_setIntegral_le_of_norm_le_const (by simp)
    (fun r hr => hC r (Ioc_subset_Icc_self hr) t ht)).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le zero_le_one,sub_zero,mul_one]

theorem path_mass_diff (ht : t ∈ Ioo (0:ℝ) 1) :
    pathImage flat q t = pathMass q t - pathCorrection q t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (image_interval hq (σ := flat) contDiff_const ht)
  have hj := (path_diagonal_int hq t).integrable
  rw [pathImage,intervalIntegral.integral_of_le zero_le_one,pathMass,
    eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← integral_sub hj hi.integrable]
  simp [pathCorrection,pathDiagonal,explicitImage]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassCorrection -/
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

def pathModel (q : ℂ → ℝ) (t : ℝ) :=
  areaChange q/t + lengthChange q/Real.sqrt t + fluxMean q/4 - pathCorrection q t

include hq
theorem path_correction_error :
    (fun t => diskAverage hq.continuous.continuousOn t - pathModel q t)
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  have h := path_mass_expansion hq
  unfold hasExpansion at h
  refine ((path_explicit_error hq (σ := flat) contDiff_const).add h).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [path_mass_diff hq ht,pathModel,diskAverage]
  ring

theorem path_correction_iff (c : ℝ) :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) c (1/2) ↔
    (fun t => pathCorrection q t - (fluxMean q/4 - c))
      =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  unfold hasExpansion
  constructor <;> intro h <;>
    refine ((path_correction_error hq).sub h).congr' ?_ EventuallyEq.rfl <;>
    filter_upwards with t <;> unfold pathModel <;> ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PathMassAnomaly -/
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

include hq
theorem disk_correction_iff (hz : fluxMean q = 0) :
    hasExpansion (diskAverage hq.continuous.continuousOn)
      (areaChange q) (lengthChange q) (constantTerm q) (1/2) ↔
    (fun t => pathCorrection q t + constantTerm q) =O[𝓝[>] 0] (fun t : ℝ => t^(1/2:ℝ)) := by
  rw [path_correction_iff hq]
  simp only [hz,zero_div,zero_sub,sub_neg_eq_add]

theorem determinant_from_correction (hz : fluxMean q = 0)
    (hc : (fun t => pathCorrection q t + constantTerm q) =O[𝓝[>] 0]
      (fun t : ℝ => t^(1/2:ℝ))) : IsRelativeDeterminant q (energyDet q) :=
  spectral_energy hq.continuous.continuousOn flat_determinant (by norm_num)
    ((disk_correction_iff hq hz).mpr hc)

theorem ratio_from_correction (hz : fluxMean q = 0)
    (hc : (fun t => pathCorrection q t + constantTerm q) =O[𝓝[>] 0]
      (fun t : ℝ => t^(1/2:ℝ))) (R : ℝ) :
    IsRelativeDeterminant q R ↔ 0 < R ∧ Real.log R = -dirichlet q / 6 - boundaryMean q / 3 :=
  path_spectral_ratio hq.continuous.continuousOn ((disk_correction_iff hq hz).mpr hc) R

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitSymbol -/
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

def speedRatio (m s d : ℝ) := 1 - m*d/(4*s)

def opticalSymbol (w : ℂ → ℝ) (s b : ℝ) (y x : ℂ) :=
  rayTilt w b y x * speedRatio (w x*w y) s (rayPhase b y x) +
    w y * rayPhase b y x * (Δ w) x / 4 -
    (w y * rayPhase b y x)^2 * gradientSq w x / (16*s)

def rimSpeed (w : ℂ → ℝ) (y x : ℂ) := w y * (w x + fderiv ℝ w x x)

def interiorSymbol (w : ℂ → ℝ) (s : ℝ) (y x : ℂ) (d : ℝ) :=
  rayTilt w 0 y x * speedRatio (w x*w y) s d +
    w y * d * (Δ w) x / 4 - (w y * d)^2 * gradientSq w x / (16*s)

theorem symbol_split (w : ℂ → ℝ) (s b : ℝ) (y x : ℂ) :
    opticalSymbol w s b y x = interiorSymbol w s y x (rayPhase b y x) -
      b*rimSpeed w y x * speedRatio (w x*w y) s (rayPhase b y x) := by
  unfold opticalSymbol interiorSymbol rimSpeed
  rw [tilt_cancellation,tilt_cancellation]
  ring

include hw in
theorem fault_symbol (hs : 0 < s) (h : b = 0 ∨ b = slack y) (x : ℂ) :
    rayFault w s b y x =
      (opticalRay w s b y x / (w x)^2) * (opticalSymbol w s b y x/s) := by
  rw [rayFault,optical_lap_defect hw,optical_grad_defect hw h]
  congr 1
  unfold opticalSymbol speedRatio opticalPhase
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitProduct -/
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

def rayWeight (w : ℂ → ℝ) (s b : ℝ) (y x : ℂ) :=
  fluxGaussian s (w x*w y*rayPhase b y x)

def imageSymbol (w : ℂ → ℝ) (a s : ℝ) (y x : ℂ) :=
  (rayWeight w a 0 y x - rayWeight w a (slack y) y x) *
  (rayWeight w s 0 y x * opticalSymbol w s 0 y x -
    rayWeight w s (slack y) y x * opticalSymbol w s (slack y) y x)

theorem ray_weight_value (w : ℂ → ℝ) (s b : ℝ) (y x : ℂ) :
    opticalRay w s b y x = (w x*w y/(4*π*s))*rayWeight w s b y x := rfl

include hσ in
theorem image_symbol (ha : 0 < a) (hs : 0 < s) (q : ℂ → ℝ) (y x : ℂ) :
    opticalImage (metricRoot σ) (fun _ => 1) a y x * imageFault σ q s y x =
      fluxScale a s * (q y * metricRoot σ y ^ 2 * imageSymbol (metricRoot σ) a s y x) := by
  have hw := metricRoot_smooth hσ
  have hx := metricRoot_pos σ x
  rw [opticalImage,imageFault,fault_symbol hw hs (.inl rfl),
    fault_symbol hw hs (.inr rfl)]
  simp only [ray_weight_value,fluxScale,imageSymbol]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitFusion -/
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

theorem ray_weight_flat (w : ℂ → ℝ) (s : ℝ) (y x : ℂ) :
    rayWeight w s 0 y x = fluxGaussian s (w x*w y*‖x-y‖^2) := by
  simp [rayWeight,rayPhase]

theorem ray_weight_reflect (w : ℂ → ℝ) (s : ℝ) (y x : ℂ) :
    rayWeight w s (slack y) y x =
      rayWeight w s 0 y x * fluxGaussian s (w x*w y*(slack y*slack x)) := by
  rw [ray_weight_flat,rayWeight,rayPhase,mul_add,fluxGaussian_add]

theorem ray_weight_fusion (ha : 0 < a) (hs : 0 < s) (w : ℂ → ℝ) (b : ℝ) (y x : ℂ) :
    rayWeight w a b y x * rayWeight w s b y x = rayWeight w (fuse a s) b y x :=
  fuse_product ha hs _

theorem wall_fusion (ha : 0 < a) (hs : 0 < s) (w : ℂ → ℝ) (y x : ℂ) :
    (rayWeight w a 0 y x - rayWeight w a (slack y) y x) * rayWeight w s (slack y) y x *
      speedRatio (w x*w y) s (rayPhase (slack y) y x) =
    fluxDensity s (fuse a s) (w x*w y*‖x-y‖^2) (w x*w y*(slack y*slack x)) := by
  rw [sub_mul,ray_weight_fusion ha hs,ray_weight_reflect w (fuse a s),
    ray_weight_reflect w s,mul_left_comm,ray_weight_flat w a,ray_weight_flat w s,
    ray_weight_flat w (fuse a s),fluxDensity,speedRatio,rayPhase]
  simp only [← fuse_product ha hs]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitParts -/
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

def innerFault (w : ℂ → ℝ) (s k : ℝ) (y x : ℂ) :=
  rayWeight w k 0 y x * interiorSymbol w s y x (‖x-y‖^2)

def wallFault (w : ℂ → ℝ) (s k : ℝ) (y x : ℂ) :=
  slack y * rimSpeed w y x *
    fluxDensity s k (w x*w y*‖x-y‖^2) (w x*w y*(slack y*slack x))

def crossFault (w : ℂ → ℝ) (a s : ℝ) (y x : ℂ) :=
  rayWeight w a (slack y) y x * rayWeight w s 0 y x *
    interiorSymbol w s y x (‖x-y‖^2) +
  (rayWeight w a 0 y x - rayWeight w a (slack y) y x) * rayWeight w s (slack y) y x *
    interiorSymbol w s y x (rayPhase (slack y) y x)

theorem symbols_split (ha : 0 < a) (hs : 0 < s) (w : ℂ → ℝ) (y x : ℂ) :
    imageSymbol w a s y x = innerFault w s (fuse a s) y x +
      wallFault w s (fuse a s) y x - crossFault w a s y x := by
  rw [imageSymbol,symbol_split,symbol_split,innerFault,wallFault,crossFault,
    ← wall_fusion ha hs,← ray_weight_fusion ha hs,
    show rayPhase 0 y x = ‖x-y‖^2 by simp [rayPhase]]
  ring

theorem interior_flat (s : ℝ) (y x : ℂ) (d : ℝ) :
    interiorSymbol (fun _ => 1) s y x d = 0 := by
  have e : (Δ (fun _ : ℂ => (1:ℝ))) x = 0 := by
    rw [lap_direction contDiff_const]
    unfold direction
    simp
  simp [interiorSymbol,e,gradientSq,direction,rayTilt]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitRegular -/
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

def weightedFault (q w : ℂ → ℝ) (F : ℂ → ℂ → ℝ) (y x : ℂ) :=
  q y*w y^2 * F y x

include hw
theorem tilt_pair_cont :
    Continuous (Function.uncurry (rayTilt w 0)) := by
  have he := hw.continuous_fderiv (by simp)
  have hc := hw.continuous
  unfold Function.uncurry rayTilt
  fun_prop

theorem symbol_pair_cont {D : ℂ → ℂ → ℝ} (hd : Continuous (Function.uncurry D)) (s : ℝ) :
    Continuous (fun p : ℂ × ℂ => interiorSymbol w s p.1 p.2 (D p.1 p.2)) := by
  have h := tilt_pair_cont hw
  have hg := gradient_cont hw
  have hl := jet_lap_cont hw
  have hc := hw.continuous
  unfold Function.uncurry at hd h
  unfold interiorSymbol speedRatio
  fun_prop

theorem ray_pair_cont {b : ℂ → ℝ} (hb : Continuous b) (s : ℝ) :
    Continuous (fun p : ℂ × ℂ => rayWeight w s (b p.1) p.1 p.2) := by
  have hc := hw.continuous
  unfold rayWeight fluxGaussian rayPhase slack
  fun_prop

theorem rim_speed_cont : Continuous (Function.uncurry (rimSpeed w)) := by
  have hc := hw.continuous
  have he := hw.continuous_fderiv (by simp)
  unfold Function.uncurry rimSpeed
  fun_prop

theorem wall_pair_cont (s k : ℝ) :
    Continuous (Function.uncurry (wallFault w s k)) := by
  have hc := hw.continuous
  have he := rim_speed_cont hw
  unfold Function.uncurry at he
  unfold Function.uncurry wallFault fluxDensity fluxGaussian slack
  fun_prop

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## FaultSplitMass -/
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

theorem pairMass_sub {F G : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
    (hg : Continuous (Function.uncurry G)) :
    pairMass (fun y x => F y x - G y x) = pairMass F - pairMass G := by
  have hn : Continuous (Function.uncurry (fun y x => (-1:ℝ)*G y x)) :=
    continuous_const.mul hg
  have h := pairMass_add hf hn
  rw [pairMass_mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

include hw
theorem inner_pair_cont (s k : ℝ) :
    Continuous (Function.uncurry (innerFault w s k)) := by
  have hd : Continuous (Function.uncurry (fun y x : ℂ => ‖x-y‖^2)) :=
    (continuous_snd.sub continuous_fst).norm.pow 2
  exact (ray_pair_cont hw continuous_const k).mul (symbol_pair_cont hw hd s)

theorem cross_pair_cont (a s : ℝ) :
    Continuous (Function.uncurry (crossFault w a s)) := by
  have hd : Continuous (Function.uncurry (fun y x : ℂ => ‖x-y‖^2)) :=
    (continuous_snd.sub continuous_fst).norm.pow 2
  have hp : Continuous (Function.uncurry (fun y x => rayPhase (slack y) y x)) :=
    hd.add ((slack_smooth.continuous.comp continuous_fst).mul
      (slack_smooth.continuous.comp continuous_snd))
  have hr := ray_pair_cont hw slack_smooth.continuous
  have he := ray_pair_cont hw (b := fun _ => 0) continuous_const
  exact (((hr a).mul (he s)).mul (symbol_pair_cont hw hd s)).add
    ((((he a).sub (hr a)).mul (hr s)).mul (symbol_pair_cont hw hp s))

include hq in
theorem weighted_pair_cont {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (weightedFault q w F)) :=
  ((hq.continuous.comp continuous_fst).mul ((hw.continuous.comp continuous_fst).pow 2)).mul hf

end DiskDet.Sobolev.DirichletHeat

end
end
