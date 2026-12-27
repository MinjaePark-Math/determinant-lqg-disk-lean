import DiskDet.DiskPolarIntegral
import DiskDet.PolarFlux
import DiskDet.DiskAnomaly

/-! # Directional divergence on the disk from the two polar derivatives -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral


open Complex
open scoped Real

def Component (v : ℂ) (L : ℂ →L[ℝ] ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → L u • u + L (u*I) • (u*I) = v

theorem component_re : Component 1 reCLM := by
  intro u hu
  have h := normSq_eq_norm_sq u
  rw [normSq_apply,hu,one_pow] at h
  apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith

theorem component_im : Component I imCLM := by
  intro u hu
  have h := normSq_eq_norm_sq u
  rw [normSq_apply,hu,one_pow] at h
  apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith

theorem int_open {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntegrableOn g (Ioo a b) :=
  (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {v : ℂ} {L : ℂ →L[ℝ] ℝ}

include hg in
theorem along_line (hv : Component v L) (θ : ℝ) :
    (∫ r in Ioo (0:ℝ) 1, r * fderiv ℝ g (r • circleMap 0 1 θ) v) =
      g (circleMap 0 1 θ) * L (circleMap 0 1 θ) +
      ∫ r in Ioo (0:ℝ) 1, angularPart g L r θ := by
  let u := circleMap 0 1 θ
  have hn : ‖u‖ = 1 := by simp [u,norm_circleMap_zero]
  have hf : Continuous (fun r : ℝ => (g (r • u) + r * fderiv ℝ g (r • u) u) * L u) := by
    have := hg.continuous
    have hd := hg.continuous_fderiv (by simp)
    fun_prop
  have hd : Continuous (fun r => angularPart g L r θ) :=
    (angular_cont hg L).comp (continuous_id.prodMk continuous_const)
  rw [← radial_integral hg L u,← integral_add (int_open hf _ _) (int_open hd _ _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  change r * fderiv ℝ g (r • u) v = _
  rw [← hv u hn,map_add,map_smul,map_smul]
  change _ = (g (r • u) + r * fderiv ℝ g (r • u) u) * L u +
    (fderiv ℝ g (r • u) (r • (u*I)) * L (u*I) - g (r • u) * L u)
  rw [map_smul]
  simp only [smul_eq_mul]
  ring

include hg in
theorem disk_divergence (hv : Component v L) :
    (∫ z in D, fderiv ℝ g z v) = 2*π * boundaryMean (fun z => g z * L z) := by
  have ha : IntegrableOn (Function.uncurry (angularPart g L))
      (Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π) :=
    ((angular_cont hg L).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  unfold IntegrableOn at ha
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at ha
  have hb : Continuous (fun θ => g (circleMap 0 1 θ) * L (circleMap 0 1 θ)) :=
    (hg.continuous.comp (continuous_circleMap _ _)).mul
      (L.continuous.comp (continuous_circleMap _ _))
  rw [disk_polar ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)]
  simp_rw [along_line hg hv]
  have h := ha.integral_prod_right
  change Integrable (fun θ => ∫ r in Ioo (0:ℝ) 1, angularPart g L r θ)
    (volume.restrict (Ioo (-π) π)) at h
  rw [integral_add (int_open hb _ _) h,← integral_integral_swap ha]
  simp_rw [angular_zero hg L,integral_zero,add_zero]
  exact angular_integral (fun z => g z * L z)

end DiskDet.Sobolev.Spectral

