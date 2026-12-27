import DiskDet.DiskGreenError

/-! ## WallScaleConstant -/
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

variable {m : ℝ}

def constantWall (m a s : ℝ) (y x : ℂ) :=
  fluxScale a s * (m^2 * (slack y *
    fluxDensity s (fuse a s) (m*‖x-y‖^2) (m*(slack y*slack x))))

theorem flux_rescale (hm : 0 < m) (hs : 0 < s) (d : ℝ) :
    fluxGaussian s (m*d) = fluxGaussian (s/m) d := by
  unfold fluxGaussian
  congr 1
  field_simp

theorem density_rescale (hm : 0 < m) (hs : 0 < s) (hk : 0 < k) (d B : ℝ) :
    fluxDensity s k (m*d) (m*B) = fluxDensity (s/m) (k/m) d B := by
  unfold fluxDensity
  rw [flux_rescale hm hk,flux_rescale hm hs,flux_rescale hm hk]
  congr 2
  field_simp

theorem fuse_rescale (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) :
    fuse a s / m = fuse (a/m) (s/m) := by
  unfold fuse
  field_simp

theorem wall_rescale (hm : 0 < m) (ha : 0 < a) (hs : 0 < s) (y x : ℂ) :
    constantWall m a s y x = (1/m) * (fluxScale (a/m) (s/m) *
      (slack y * rayLift (fluxDensity (s/m) (fuse (a/m) (s/m))) y x)) := by
  rw [constantWall,density_rescale hm hs (fuse_pos ha hs),fuse_rescale hm ha hs,rayLift]
  unfold fluxScale
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallScaleMass -/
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

variable {m : ℝ}


theorem wall_scale_mass (hm : 0 < m) (ht : s ∈ Ioo 0 t) :
    pairMass (constantWall m (t-s) s) = (1/m) *
      correctionIntegrand flat (fun _ => 1) (t/m) (s/m) := by
  have ha := sub_pos.mpr ht.2
  have hs := ht.1
  have he : s/m ∈ Ioo 0 (t/m) :=
    ⟨div_pos hs hm, (div_lt_div_iff_of_pos_right hm).mpr ht.2⟩
  rw [correction_mass he, ← sub_div,← model_mass (div_pos hs hm)
    (fuse_pos (div_pos ha hm) (div_pos hs hm))]
  unfold pairMass
  simp_rw [wall_rescale hm ha hs,integral_const_mul]

theorem bulk_rescale (hm : 0 < m) (ht : 0 < t) (s : ℝ) :
    (1/m)*bulkTime (t/m) (s/m) = bulkTime t s := by
  unfold bulkTime
  field_simp

theorem wall_scale_error (hm : 0 < m) (ht : s ∈ Ioo 0 t) :
    ‖pairMass (constantWall m (t-s) s) - bulkTime t s‖ ≤
      768*Real.sqrt π*Real.sqrt (t/m)/t := by
  have hp := ht.1.trans ht.2
  have he : s/m ∈ Ioo 0 (t/m) :=
    ⟨div_pos ht.1 hm, (div_lt_div_iff_of_pos_right hm).mpr ht.2⟩
  rw [wall_scale_mass hm ht,← bulk_rescale hm hp,← mul_sub,norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/m)]
  refine (mul_le_mul_of_nonneg_left (flux_scaled_error he) (by positivity : 0 ≤ 1/m)).trans_eq ?_
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallScaleRotation -/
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

variable {m : ℝ}


theorem disk_rotation (c : Circle) (g : ℂ → ℝ) :
    (∫ z in D, g ((c:ℂ)*z)) = ∫ z in D, g z := by
  have he := (_root_.rotation c).measurePreserving.integral_comp
    (_root_.rotation c).toHomeomorph.measurableEmbedding (D.indicator g)
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,← he]
  apply integral_congr_ae
  filter_upwards with z
  have h : _root_.rotation c z ∈ D ↔ z ∈ D := by simp [D]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,indicator_of_mem (h.mpr hz),rotation_apply]
  rw [indicator_of_notMem hz,indicator_of_notMem (mt h.mp hz)]

theorem wall_rotation (c : Circle) (m a s : ℝ) (y x : ℂ) :
    constantWall m a s ((c:ℂ)*y) ((c:ℂ)*x) = constantWall m a s y x := by
  simp [constantWall,slack,← mul_sub]

def wallColumn (m a s : ℝ) (y : ℂ) := ∫ x in D, constantWall m a s y x

theorem wall_column_rotation (c : Circle) (m a s : ℝ) (y : ℂ) :
    wallColumn m a s ((c:ℂ)*y) = wallColumn m a s y := by
  unfold wallColumn
  rw [← disk_rotation c (constantWall m a s ((c:ℂ)*y))]
  simp_rw [wall_rotation]

theorem wall_column_cont (m a s : ℝ) : Continuous (wallColumn m a s) := by
  refine integral_column_cont (F := constantWall m a s) ?_ measurableSet_ball (Subset.refl D)
  unfold Function.uncurry constantWall slack fluxDensity fluxGaussian
  fun_prop

theorem wall_column_uniform (hd : 0 < d) (hm : d ≤ m) (ht : s ∈ Ioo 0 t) :
    ‖(∫ y in D, wallColumn m (t-s) s y) - bulkTime t s‖ ≤
      (768*Real.sqrt π/Real.sqrt d)*(Real.sqrt t/t) := by
  have hp := ht.1.trans ht.2
  refine (wall_scale_error (hd.trans_le hm) ht).trans ?_
  rw [Real.sqrt_div hp.le]
  calc
    _ ≤ 768*Real.sqrt π*(Real.sqrt t/Real.sqrt d)/t := by gcongr
    _ = _ := by ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAveragePolar -/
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

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

theorem surface_paired (F : ℂ → ℂ → ℝ) :
    (∫ y in D, F (‖y‖⁻¹ • y) y) =
      ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π, p.1 * F (circleMap 0 1 p.2) (p.1 • circleMap 0 1 p.2) := by
  let S := (Iio (1:ℝ) ×ˢ (univ : Set ℝ))
  have hm : MeasurableSet S := measurableSet_Iio.prod MeasurableSet.univ
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm,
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
  · simp only [indicator_of_mem (hw.mpr h),indicator_of_mem (hv.mpr h),smul_eq_mul]
    rw [Complex.norm_polarCoord_symm,abs_of_pos hpos,polar_point,inv_smul_smul₀ hpos.ne']
  · simp only [indicator_of_notMem (mt hw.mp h),indicator_of_notMem (mt hv.mp h),smul_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAverageFubini -/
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

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

include hi in
theorem polar_rotate (z : ℂ) (r θ : ℝ) :
    F z (r • circleMap 0 1 θ) = F z (r • (1:ℂ)) := by
  let c : Circle := ⟨circleMap 0 1 θ, by
    change dist (circleMap 0 1 θ) (0:ℂ) = 1
    simp [norm_circleMap_zero]⟩
  simpa only [mul_smul_comm,mul_one] using hi z c (r • (1:ℂ))

def angleColumn (F : ℂ → ℂ → ℝ) (θ : ℝ) :=
  ∫ r in Ioo (0:ℝ) 1, r * F (circleMap 0 1 θ) (r • (1:ℂ))

include hf hi in
theorem surface_fubini :
    (∫ y in D, F (‖y‖⁻¹ • y) y) = ∫ θ in Ioo (-π) π, angleColumn F θ := by
  let g := fun p : ℝ × ℝ => p.1 * F (circleMap 0 1 p.2) (p.1 • (1:ℂ))
  have hg : Continuous g :=
    continuous_fst.mul (hf.comp (show Continuous (fun p : ℝ × ℝ =>
      (circleMap 0 1 p.2,p.1 • (1:ℂ))) by fun_prop))
  have he : Integrable g ((volume.restrict (Ioo (0:ℝ) 1)).prod
      (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [surface_paired, Measure.volume_eq_prod,← Measure.prod_restrict]
  simp_rw [polar_rotate hi]
  exact integral_prod_symm g he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAverageCircle -/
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

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

include hf hi
theorem fixed_radius_mass (z : ℂ) :
    (∫ y in D, F z y) = 2*π * ∫ r in Ioo (0:ℝ) 1, r * F z (r • (1:ℂ)) := by
  have hc : Continuous (Function.uncurry (fun _ : ℂ => F z)) :=
    (column_cont hf z).comp continuous_snd
  have he := surface_fubini hc (fun _ => hi z)
  unfold angleColumn at he
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
    show π - -π = 2*π by ring] at he
  exact he

theorem angular_lift :
    (∫ y in D, F (‖y‖⁻¹ • y) y) = boundaryMean (fun z => ∫ y in D, F z y) := by
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [surface_fubini hf hi,← surface_angle,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  exact (fixed_radius_mass hf hi (circleMap 0 1 θ)).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAverageWall -/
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

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

theorem disk_parameter_cont {E : Type} [MetricSpace E] [ProperSpace E]
    {G : E → ℂ → ℝ} (hg : Continuous (Function.uncurry G)) :
    Continuous (fun y => ∫ x in D, G y x) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K,hK⟩ := ((isCompact_closedBall z 1).prod (isCompact_closedBall (0:ℂ) 1)
    ).exists_bound_of_continuousOn hg.continuousOn
  refine continuousAt_of_dominated (F := G) (bound := fun _ => K) ?_ ?_
    (integrableOn_const measure_ball_lt_top.ne) ?_
  · exact Eventually.of_forall fun y =>
      (hg.comp (continuous_const (y := y) |>.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hK (y,x) ⟨hy,ball_subset_closedBall hx⟩
  · exact ae_of_all _ fun x => (hg.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt

def angularWall (σ q : ℂ → ℝ) (a s : ℝ) (z y : ℂ) :=
  q z*(1+polarDerivative σ z)*wallColumn (diskDensity σ z) a s y

def frozenWall (σ q : ℂ → ℝ) (t s : ℝ) :=
  ∫ y in D, angularWall σ q (t-s) s (‖y‖⁻¹ • y) y

include hq hσ in
theorem angular_wall_cont (a s : ℝ) :
    Continuous (Function.uncurry (angularWall σ q a s)) := by
  have hd := (density_regular hσ).continuous
  have he : Continuous (fun p : ℂ × ℂ => wallColumn (diskDensity σ p.1) a s p.2) := by
    refine disk_parameter_cont (G := fun p : ℂ × ℂ => constantWall (diskDensity σ p.1) a s p.2) ?_
    unfold Function.uncurry constantWall fluxDensity fluxGaussian slack
    fun_prop
  exact ((hq.continuous.comp continuous_fst).mul
    (continuous_const.add ((polar_derivative_cont hσ).comp continuous_fst))).mul he

theorem angular_wall_rotation (σ q : ℂ → ℝ) (a s : ℝ) (z : ℂ) (c : Circle) (y : ℂ) :
    angularWall σ q a s z (c*y) = angularWall σ q a s z y := by
  rw [angularWall,angularWall,wall_column_rotation]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAverageEstimate -/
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

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

include hq hσ in
theorem frozen_wall_formula (t s : ℝ) :
    frozenWall σ q t s =
      boundaryMean (fun z => ∫ y in D, angularWall σ q (t-s) s z y) :=
  angular_lift (angular_wall_cont hq hσ (t-s) s) (angular_wall_rotation σ q (t-s) s)

theorem angular_wall_estimate {K : ℝ} (hd : 0 < d)
    (hl : d ≤ diskDensity σ z) (hb : ‖q z*(1+polarDerivative σ z)‖ ≤ K)
    (ht : s ∈ Ioo 0 t) :
    ‖(∫ y in D, angularWall σ q (t-s) s z y) -
        bulkTime t s * (q z*(1+polarDerivative σ z))‖ ≤
      K*((768*Real.sqrt π/Real.sqrt d)*(Real.sqrt t/t)) := by
  unfold angularWall
  rw [integral_const_mul,mul_comm (bulkTime t s),← mul_sub,norm_mul]
  exact mul_le_mul hb (wall_column_uniform hd hl ht) (norm_nonneg _)
    ((norm_nonneg _).trans hb)

theorem boundary_difference {f g : ℂ → ℝ} (hh : Continuous f) (hg : Continuous g)
    {K : ℝ} (h : ∀ z, ‖z‖ = 1 → ‖f z - g z‖ ≤ K) :
    ‖boundaryMean f - boundaryMean g‖ ≤ K := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*π by positivity)
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),← norm_mul,mul_sub,← surface_angle,
    ← surface_angle,← integral_sub (angle_integrable hh) (angle_integrable hg)]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    (fun θ _ => h (circleMap 0 1 θ) (by simp [norm_circleMap_zero]))).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimAverageUniform -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate Real
open InnerProductSpace HarmonicMass Asymptotics
variable {s t a k d B : ℝ} {x y : ℂ}

variable {q σ : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hσ : ContDiff ℝ ∞ σ)
variable {r u θ : ℝ} {z : ℂ}

variable {m : ℝ}


variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))
variable (hi : ∀ z : ℂ, ∀ c : Circle, ∀ y : ℂ, F z ((c:ℂ)*y) = F z y)

include hq hσ in
theorem frozen_wall_error {K : ℝ} (hd : 0 < d)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → d ≤ diskDensity σ z)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖q z*(1+polarDerivative σ z)‖ ≤ K) (ht : s ∈ Ioo 0 t) :
    ‖frozenWall σ q t s - bulkTime t s * wallMean σ q‖ ≤
      K*((768*Real.sqrt π/Real.sqrt d)*(Real.sqrt t/t)) := by
  rw [frozen_wall_formula hq hσ,wallMean,← boundary_scale]
  exact boundary_difference (disk_parameter_cont (angular_wall_cont hq hσ _ _))
    (continuous_const.mul (hq.continuous.mul (continuous_const.add (polar_derivative_cont hσ))))
    (fun z hz => angular_wall_estimate hd (hl z hz) (hb z hz) ht)

theorem rim_data {g f : ℝ × ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ p, 0 < f p) :
    ∃ K d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      d ≤ f (u,z) ∧ ‖g (u,z)‖ ≤ K := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨p,_,hl⟩ := hk.exists_isMinOn (show (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1).Nonempty from
      ⟨(0,0),by simp⟩) hf.continuousOn
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨K,f p,hp p,fun u hu z hz => ?_⟩
  have h : (u,z) ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1 := ⟨hu,by simp [hz]⟩
  exact ⟨hl h,hK _ h⟩

include hq in
theorem frozen_wall_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
    ‖frozenWall (line flat q u) q t s - bulkTime t s * wallMean (line flat q u) q‖ ≤
      C*(Real.sqrt t/t) := by
  have hc : Continuous (fun p : ℝ × ℂ => diskDensity (line flat q p.1) p.2) :=
    by
      have h := hq.continuous
      unfold diskDensity line flat
      fun_prop
  have he : Continuous (fun p : ℝ × ℂ => q p.2*(1+polarDerivative (line flat q p.1) p.2)) := by
    simp_rw [line_normal hq]
    exact (hq.continuous.comp continuous_snd).mul (continuous_const.add
      (continuous_fst.mul ((polar_derivative_cont hq).comp continuous_snd)))
  obtain ⟨K,d,hd,h⟩ := rim_data hc he (fun _ => density_positive _ _)
  refine ⟨K*(768*Real.sqrt π/Real.sqrt d),fun u hu t s ht => ?_⟩
  rw [mul_assoc K]
  exact frozen_wall_error hq (disk_line_smooth hq u) hd
    (fun z hz => (h u hu z hz).1) (fun z hz => (h u hu z hz).2) ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRaySymbol -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)

def symbolCost (M : ℝ) := 2*M^2 * (1+M^2/4) + M^2/4 + M^3/16

theorem symbolCost_nonneg (hm : 0 < M) : 0 ≤ symbolCost M := by
  unfold symbolCost
  positivity

include h in
theorem OpticalBounds.interior (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D) (hd : ‖x-y‖^2 ≤ d) :
    ‖interiorSymbol w s y x d‖ ≤ symbolCost M * d * (1+d/s) := by
  have hm := h.pos
  have hp := (sq_nonneg _).trans hd
  have ht : ‖rayTilt w 0 y x‖ ≤ 2*M^2*d := by
    have he := h.tilt hx hy (le_refl 0)
    simp only [rayPhase, zero_mul, add_zero] at he
    exact he.trans (by gcongr)
  unfold interiorSymbol speedRatio
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul (rayTilt _ _ _ _)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (norm_nonneg _)) le_rfl) le_rfl).trans ?_
  simp only [norm_mul, norm_div, norm_pow, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg hs.le, norm_one, Real.norm_ofNat]
  calc
    _ ≤ 2*M^2*d * (1 + M*M*d/(4*s)) + M*d*M/4 + (M*d)^2*M/(16*s) := by
      gcongr <;> first | exact h.value hx | exact h.value hy | exact h.lap x hx | exact h.energy x hx
    _ ≤ _ := by
      unfold symbolCost
      field_simp
      linarith [show 0 ≤ M^2*d*s by positivity, sq_nonneg d, show 0 ≤ M*d*s by positivity]


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayDecay -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

def quarticCost (L : ℝ) := (1+8*L)^4

theorem quartic_decay (hL : 0 < L) (hu : 0 ≤ U) :
    (1+U)^4 * Real.exp (-(U/L)) ≤ quarticCost L * Real.exp (-(U/L/2)) := by
  have e : 1+U ≤ (1+8*L) * Real.exp (U/(8*L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 4)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  unfold quarticCost
  congr 2
  push_cast
  ring

theorem cross_envelope (hL : 0 < L) (ht : 0 < t) (hk : 0 < k)
    (hd : d ≤ 4*k*U) (hb : b^2 ≤ 16*t*U) :
    Real.exp (-(U/L/2)) ≤ wallFactor (L*t) (L*k) b d := by
  unfold wallFactor halfGaussian fluxGaussian
  rw [← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hd ht.le,mul_le_mul_of_nonneg_left hb hk.le]

theorem cross_decay (hL : 0 < L) (ht : 0 < t) (hk : 0 < k) (hu : 0 ≤ U)
    (hd : d ≤ 4*k*U) (hb : b^2 ≤ 16*t*U) :
    (1+U)^4 * Real.exp (-(U/L)) ≤ quarticCost L * wallFactor (L*t) (L*k) b d :=
  (quartic_decay hL hu).trans (mul_le_mul_of_nonneg_left
    (cross_envelope hL ht hk hd hb) (by unfold quarticCost; positivity))

theorem lower_damping (hm : 1/L ≤ m) (hu : 0 ≤ U) :
    Real.exp (-(m*U)) ≤ Real.exp (-(U/L)) := by
  rw [Real.exp_le_exp,neg_le_neg_iff,div_eq_mul_one_div,mul_comm U]
  exact mul_le_mul_of_nonneg_right hm hu

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayPhase -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

def jointPhase (a s p d : ℝ) := p/(4*a) + d/(4*s)

theorem joint_bounds (ha : 0 < a) (hs : 0 < s) {e : ℝ}
    (he : 0 ≤ e) (hp : e ≤ p) (hd : e ≤ d) (hb : b^2 ≤ 4*(p+d)) :
    0 ≤ jointPhase a s p d ∧ d ≤ 4*s*jointPhase a s p d ∧
    e ≤ 4*fuse a s*jointPhase a s p d ∧ b^2 ≤ 16*(a+s)*jointPhase a s p d := by
  have h₁ := he.trans hp
  have h₂ := he.trans hd
  unfold jointPhase fuse
  refine ⟨by positivity, ?_, ?_, hb.trans ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith
  · field_simp
    linarith [show 0 ≤ a^2*d by positivity, show 0 ≤ s^2*p by positivity]

theorem joint_weight (a s p d m : ℝ) :
    fluxGaussian a (m*p) * fluxGaussian s (m*d) = Real.exp (-(m*jointPhase a s p d)) := by
  unfold fluxGaussian jointPhase
  rw [← Real.exp_add]
  congr 1
  ring

theorem joint_polynomial (hs : 0 < s) (hu : 0 ≤ U) (hd : 0 ≤ d) (he : d ≤ 4*s*U) :
    d*(1+d/s) ≤ 16*s*(1+U)^4 := by
  calc
    _ ≤ (4*s*U)*(1+(4*s*U)/s) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith [show 0 ≤ U^4 by positivity, show 0 ≤ U^3 by positivity, sq_nonneg U]

include h in
theorem OpticalBounds.product_low (hx : x ∈ D) (hy : y ∈ D) : 1/M^2 ≤ w x*w y := by
  have hm := h.pos
  rw [show 1/M^2 = 1/M*(1/M) by ring]
  exact (mul_le_mul (h.low x hx) (h.low y hy)
    (by positivity) (h.positive hx).le)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayProduct -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

def crossCost (M : ℝ) := symbolCost M * 16 * quarticCost (M^2)

include h in
theorem OpticalBounds.cross_product (ha : 0 < a) (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D)
    (hp : ‖x-y‖^2 ≤ p) (hd : ‖x-y‖^2 ≤ d) (hb : slack y^2 ≤ 4*(p+d)) :
    ‖fluxGaussian a (w x*w y*p) * fluxGaussian s (w x*w y*d) * interiorSymbol w s y x d‖ ≤
      crossCost M * s * wallFactor (M^2*(a+s)) (M^2*fuse a s) (slack y) (‖x-y‖^2) := by
  have hm := h.pos
  have hc := symbolCost_nonneg hm
  obtain ⟨hu,he,hk,ht⟩ := joint_bounds ha hs (sq_nonneg _) hp hd hb
  rw [joint_weight,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  have hi := h.interior hs hx hy hd
  rw [mul_assoc] at hi
  refine (mul_le_mul (hi.trans (mul_le_mul_of_nonneg_left
      (joint_polynomial hs hu ((sq_nonneg _).trans hd) he) hc))
    (lower_damping (h.product_low hx hy) hu) (Real.exp_pos _).le (by positivity)).trans ?_
  have H := cross_decay (sq_pos_of_pos hm) (add_pos ha hs) (fuse_pos ha hs) hu hk ht
  unfold crossCost
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left H
    (by positivity : 0 ≤ symbolCost M * 16 * s)) (le_of_eq (by ring)))
  exact le_of_eq (by ring)

theorem wallFactor_pos (t k b d : ℝ) : 0 < wallFactor t k b d :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem crossCost_nonneg (hm : 0 < M) : 0 ≤ crossCost M :=
  mul_nonneg (mul_nonneg (symbolCost_nonneg hm) (by norm_num)) (by unfold quarticCost; positivity)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayPoint -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

include h in
theorem OpticalBounds.cross (ha : 0 < a) (hs : 0 < s) (hx : x ∈ D) (hy : y ∈ D) :
    ‖crossFault w a s y x‖ ≤ 3*crossCost M * s *
      wallFactor (M^2*(a+s)) (M^2*fuse a s) (slack y) (‖x-y‖^2) := by
  have hp := phase_floor hx (slack_pos hy).le y
  have hd := le_refl (‖x-y‖^2)
  have hb := ray_separation hx hy
  have e₁ := h.cross_product ha hs hx hy hp hd (by linarith [sq_nonneg ‖x-y‖])
  have e₂ := h.cross_product ha hs hx hy hd hp (by linarith [sq_nonneg ‖x-y‖])
  have e₃ := h.cross_product ha hs hx hy hp hp (by linarith [sq_nonneg ‖x-y‖])
  rw [crossFault,ray_weight_flat,ray_weight_flat,sub_mul,sub_mul]
  unfold rayWeight
  refine (norm_add_le _ _).trans (le_trans
    (add_le_add e₁ ((norm_sub_le _ _).trans (add_le_add e₂ e₃))) (le_of_eq (by ring)))

include h in
theorem OpticalBounds.cross_weighted (hs : s ∈ Ioo 0 t) (hx : x ∈ D) (hy : y ∈ D)
    (hqy : ‖q y‖ ≤ K) :
    ‖weightedFault q w (crossFault w (t-s) s) y x‖ ≤
      K*M^2*(3*crossCost M) * s *
        wallFactor (M^2*t) (M^2*fuse (t-s) s) (slack y) (‖x-y‖^2) := by
  have hK := (norm_nonneg _).trans hqy
  have he := h.cross (sub_pos.mpr hs.2) hs.1 hx hy
  rw [sub_add_cancel] at he
  rw [weightedFault,norm_mul,norm_mul,norm_pow]
  refine (mul_le_mul (mul_le_mul hqy (pow_le_pow_left₀ (norm_nonneg _) (h.value hy) 2)
    (sq_nonneg _) hK) he (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayMass -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {F : ℂ → ℂ → ℝ}

theorem localized_column (hk : 0 < k) (hA : 0 ≤ A) (y : ℂ)
    (hF : ∀ x ∈ D, ‖F y x‖ ≤ A * fluxGaussian k (‖x-y‖^2)) :
    ‖∫ x in D, F y x‖ ≤ A*(4*π*k) := by
  have he := (gauss_integrable hk y).const_mul A
  rw [← gauss_mass hk y,← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := D) he
    (ae_of_all _ fun _ => mul_nonneg hA (fluxGaussian_pos _ _).le))
  apply norm_integral_le_of_norm_le he.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hF x hx

theorem localized_mass (ht : 0 < t) (hk : 0 < k) (hA : 0 ≤ A)
    (hF : ∀ y ∈ D, ∀ x ∈ D, ‖F y x‖ ≤ A * wallFactor t k (slack y) (‖x-y‖^2)) :
    ‖pairMass F‖ ≤ A * (π * (Real.sqrt π * (4*Real.sqrt t))) * (4*π*(4*k)) := by
  have hc : Continuous (halfGaussian (16*t)) := by unfold halfGaussian; fun_prop
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (wall_slack_integral ht) hA) (by positivity : 0 ≤ 4*π*(4*k)))
  rw [← integral_const_mul,← integral_mul_const,pairMass]
  apply norm_integral_le_of_norm_le (disk_int
    ((continuous_const.mul (hc.comp slack_smooth.continuous)).mul continuous_const))
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  apply localized_column (F := F) (by positivity) (mul_nonneg hA (Real.exp_pos _).le)
  intro x hx
  rw [mul_assoc]
  exact hF y hy x hx

def localizedCost (A L : ℝ) := 4*A*L*Real.sqrt π*Real.sqrt L

theorem localized_scaled (hs : s ∈ Ioo 0 t) (hL : 0 < L) (hA : 0 ≤ A)
    (hF : ∀ y ∈ D, ∀ x ∈ D,
      ‖F y x‖ ≤ A*s * wallFactor (L*t) (L*fuse (t-s) s) (slack y) (‖x-y‖^2)) :
    ‖fluxScale (t-s) s * pairMass F‖ ≤ localizedCost A L * Real.sqrt t/t := by
  have hp := hs.1
  have ht := hp.trans hs.2
  have ha := sub_pos.mpr hs.2
  have he := localized_mass (mul_pos hL ht) (mul_pos hL (fuse_pos ha hp))
    (mul_nonneg hA hp.le) hF
  have h₀ : 0 ≤ fluxScale (t-s) s := by unfold fluxScale; positivity
  rw [norm_mul,Real.norm_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left he h₀).trans_eq ?_
  unfold fluxScale fuse localizedCost
  rw [sub_add_cancel,Real.sqrt_mul hL.le]
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## CrossRayUniform -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

include hq in
theorem cross_uniform :
    ∃ C : ℝ, ∀ u ∈ Icc (0:ℝ) 1, ∀ t s : ℝ, s ∈ Ioo 0 t →
      let w := metricRoot (line flat q u)
      ‖fluxScale (t-s) s * pairMass (weightedFault q w (crossFault w (t-s) s))‖ ≤
        C*(Real.sqrt t/t) := by
  obtain ⟨K,hK,hb⟩ := disk_bounds hq
  obtain ⟨M,hM⟩ := optical_path_bounds hq (σ := flat) contDiff_const
  refine ⟨localizedCost (K*M^2*(3*crossCost M)) (M^2), fun u hu t s hs => ?_⟩
  have hm := (hM u hu).pos
  have hc := crossCost_nonneg hm
  dsimp only
  rw [← mul_div_assoc]
  exact localized_scaled hs (sq_pos_of_pos hm) (by positivity)
    (fun y hy x hx => (hM u hu).cross_weighted hs hx hy (hb y hy).1)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeData -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {R : ℝ} {F G : E → ℝ} {v v' : E}

structure GaussianData (F G : E → ℝ) (R K L : ℝ) : Prop where
  nonneg : 0 ≤ K
  pos : 0 < L
  low : ∀ v, ‖v‖ ≤ R → 2*(1/L) ≤ G v
  high : ∀ v, ‖v‖ ≤ R → ‖F v‖ ≤ K
  amplitude : ∀ v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖F v-F v'‖ ≤ K*‖v-v'‖
  width : ∀ v v', ‖v‖ ≤ R → ‖v'‖ ≤ R → ‖G v-G v'‖ ≤ K*‖v-v'‖

theorem gaussian_data (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hp : ∀ v, 0 < G v) (hr : 0 ≤ R) : ∃ K L, GaussianData F G R K L := by
  have hk := isCompact_closedBall (0:E) R
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn (hg.continuous_fderiv (by simp)).continuousOn
  obtain ⟨p,_,hp'⟩ := hk.exists_isMinOn (nonempty_closedBall.mpr hr) hg.continuous.continuousOn
  have h := hp p
  refine ⟨max 0 (max a (max b c)),2/G p,le_max_left _ _,by positivity,?_,?_,?_,?_⟩
  · intro v hv
    rw [show 2*(1/(2/G p)) = G p by field_simp]
    exact hp' (mem_closedBall_zero_iff.mpr hv)
  · intro v hv
    exact (ha _ (mem_closedBall_zero_iff.mpr hv)).trans (by simp)
  · intro v v' hv hv'
    refine ((convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) hb
      (mem_closedBall_zero_iff.mpr hv') (mem_closedBall_zero_iff.mpr hv)).trans ?_
    exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)
  · intro v v' hv hv'
    refine ((convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by simp) z) hc
      (mem_closedBall_zero_iff.mpr hv') (mem_closedBall_zero_iff.mpr hv)).trans ?_
    exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WallChangeLipschitz -/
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

variable {M L K A : ℝ} (h : OpticalBounds w M)
variable {m n U p : ℝ}

variable {E : Type} [NormedAddCommGroup E]
variable {R : ℝ} {F G : E → ℝ} {v v' : E}

def dampedValue (F G : E → ℝ) (v : E) (U : ℝ) := F v * Real.exp (-(G v*U))

def changeCost (K L : ℝ) := K + K*K*L

variable (H : GaussianData F G R K L)

include H in
theorem GaussianData.cost : 0 ≤ changeCost K L := by
  have hk := H.nonneg
  have hl := H.pos
  unfold changeCost
  positivity

include H in
theorem GaussianData.damping (hv : ‖v‖ ≤ R) (hu : 0 ≤ U) :
    Real.exp (-(G v*U)) ≤ Real.exp (-(U/L)) := by
  have h := H.pos
  exact lower_damping ((show 1/L ≤ 2*(1/L) by linarith [one_div_pos.mpr h]).trans (H.low _ hv)) hu

include H in
theorem GaussianData.damped (hv : ‖v‖ ≤ R) (hu : 0 ≤ U) :
    ‖dampedValue F G v U‖ ≤ K * Real.exp (-(U/L)) := by
  rw [dampedValue,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (H.high v hv) (H.damping hv hu) (Real.exp_pos _).le H.nonneg

include H in
theorem GaussianData.change (hv : ‖v‖ ≤ R) (hv' : ‖v'‖ ≤ R) (hu : 0 ≤ U) :
    ‖dampedValue F G v U - dampedValue F G v' U‖ ≤
      changeCost K L * ‖v-v'‖ * Real.exp (-(U/L)) := by
  have h := H.pos
  have hk := H.nonneg
  have he := exp_strip_abs (one_div_pos.mpr h) hu (H.low v hv) (H.low v' hv')
  rw [show 1/L*U = U/L by ring, show ‖G v - G v'‖/(1/L) = ‖G v - G v'‖*L by field_simp] at he
  rw [dampedValue,dampedValue,show F v * Real.exp (-(G v*U)) - F v' * Real.exp (-(G v'*U)) =
    (F v-F v') * Real.exp (-(G v*U)) +
      F v'*(Real.exp (-(G v*U))-Real.exp (-(G v'*U))) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (add_le_add (mul_le_mul (H.amplitude v v' hv hv') (H.damping hv hu)
    (Real.exp_pos _).le (by positivity)) (mul_le_mul (H.high v' hv') he
    (norm_nonneg _) hk)).trans ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (H.width v v' hv hv') h.le)
      (Real.exp_pos _).le) hk)) ?_
  unfold changeCost
  exact le_of_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end
