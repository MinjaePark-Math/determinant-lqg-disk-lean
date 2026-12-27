import DiskDet.SemicircleChart
import DiskDet.DiskPolarIntegral
import DiskDet.DiskGreen

/-! # A local trace estimate for a semicircle

In a unit disk centered on the real axis, the angular derivative
controls the signed integral of a function vanishing on the diameter.
Together with radial flux this bounds the boundary average by interior
gradient energy. -/
open MeasureTheory Filter Real Topology Set
open scoped ContDiff ComplexConjugate
noncomputable section
namespace DiskDet.Semicircle
open Sobolev
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 100000

def gradSize (g : ℂ → ℝ) (z : ℂ) := ‖fderiv ℝ g z‖
def ray (r θ : ℝ) := r • circleMap 0 1 θ
def spin (g : ℂ → ℝ) (r θ : ℝ) :=
  θ * fderiv ℝ g (ray r θ) (r • (circleMap 0 1 θ * Complex.I))

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
include hg

theorem gradSize_cont : Continuous (gradSize g) :=
  (hg.continuous_fderiv (by simp)).norm

theorem spin_cont (r : ℝ) : Continuous (spin g r) := by
  have h := hg.continuous_fderiv (by simp)
  have hu := continuous_circleMap 0 1
  unfold spin ray
  fun_prop

theorem angular_primitive (r θ : ℝ) :
    HasDerivAt (fun t => t * g (ray r t)) (g (ray r θ) + spin g r θ) θ := by
  have h : HasDerivAt (ray r) (r • (circleMap 0 1 θ * Complex.I)) θ :=
    (hasDerivAt_circleMap 0 1 θ).const_smul r
  have hd := ((hg.differentiable (by simp) (ray r θ)).hasFDerivAt).comp_hasDerivAt θ h
  simpa only [Function.comp_def,one_mul,spin] using (hasDerivAt_id' θ).fun_mul hd

theorem angular_identity (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0) (r : ℝ) :
    (∫ θ in Ioo (-π) π, g (ray r θ)) = -(∫ θ in Ioo (-π) π, spin g r θ) := by
  have hu : Continuous (fun θ => g (ray r θ)) :=
    hg.continuous.comp (continuous_const.smul (continuous_circleMap 0 1))
  have ha := hu.intervalIntegrable (μ := volume) (-π) π
  have hb := (spin_cont hg r).intervalIntegrable (μ := volume) (-π) π
  have h₁ : g (ray r π) = 0 := hz _ (by simp [ray,circleMap,Complex.real_smul])
  have h₂ : g (ray r (-π)) = 0 := hz _ (by simp [ray,circleMap,Complex.real_smul,Complex.exp_neg])
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    eq_neg_iff_add_eq_zero,← intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => angular_primitive hg r t)
      (ha.add hb),h₁,h₂]
  ring

theorem angular_estimate (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ‖∫ θ in Ioo (-π) π, r * g (ray r θ)‖ ≤
      π * ∫ θ in Ioo (-π) π, r * gradSize g (ray r θ) := by
  have hb : Continuous (fun θ => r * gradSize g (ray r θ)) :=
    continuous_const.mul ((gradSize_cont hg).comp
      (continuous_const.smul (continuous_circleMap 0 1)))
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo (-π) π) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_const_mul,angular_identity hg hz,mul_neg,norm_neg,← integral_const_mul,
    ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (hi (continuous_const.mul (spin_cont hg r))).norm
    (hi (continuous_const.mul hb)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have ht : ‖θ‖ ≤ π := by rw [norm_eq_abs]; exact abs_le.mpr ⟨hθ.1.le,hθ.2.le⟩
  have hu : ‖r • (circleMap (0:ℂ) 1 θ * Complex.I)‖ ≤ 1 := by
    rw [norm_smul,norm_eq_abs,abs_of_pos hr.1,norm_mul,Complex.norm_I,mul_one]
    simpa [circleMap] using hr.2.le
  have hd := (fderiv ℝ g (ray r θ)).le_of_opNorm_le
    (le_refl (gradSize g (ray r θ))) (r • (circleMap 0 1 θ * Complex.I))
  rw [spin,norm_mul,norm_mul,norm_eq_abs,abs_of_pos hr.1,mul_left_comm π]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ht
    (hd.trans (mul_le_of_le_one_right (norm_nonneg _) hu)) (norm_nonneg _) pi_pos.le) hr.1.le

omit hg in
theorem polar_swap (hc : Continuous g) :
    Integrable (fun r => ∫ θ in Ioo (-π) π, r * g (ray r θ))
      (volume.restrict (Ioo (0:ℝ) 1)) ∧
    (∫ z in D, g z) = ∫ r in Ioo (0:ℝ) 1, ∫ θ in Ioo (-π) π, r * g (ray r θ) := by
  let F := fun r θ => r * g (ray r θ)
  have h : Continuous (Function.uncurry F) :=
    continuous_fst.mul (hc.comp (continuous_fst.smul
      ((continuous_circleMap 0 1).comp continuous_snd)))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (h.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact ⟨hi.integral_prod_left,(Spectral.disk_polar hc).trans (integral_integral_swap (f := F) hi).symm⟩

theorem disk_mean_estimate (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0) :
    ‖∫ z in D, g z‖ ≤ π * ∫ z in D, gradSize g z := by
  obtain ⟨hi,h⟩ := polar_swap hg.continuous
  obtain ⟨hj,k⟩ := polar_swap (gradSize_cont hg)
  rw [h,k,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm (hj.const_mul π) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact angular_estimate hg hz hr

theorem half_flux (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0) :
    π * avg 0 1 g = ∫ z in D, Neumann.flux g z := by
  have he := reflection (x := 0) (r := 1) (f := g)
    hg.continuous.continuousOn.circleIntegrable'
  have h : avg 0 1 (fun w => g w + g (conj w)) = avg 0 1 g := by
    unfold avg
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    intro t ht
    have hh := arch_im 0 (by norm_num : (0:ℝ)<1) ht
    simp only [hz _ (show (conj (circleMap ((0:ℝ):ℂ) 1 t)).im ≤ 0 by
      rw [Complex.conj_im];exact neg_nonpos.mpr hh),add_zero]
  rw [← h,he,Neumann.integral_flux hg,Complex.ofReal_zero]
  ring

theorem half_trace (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0) :
    π * |avg 0 1 g| ≤ (2 * π + 1) * ∫ z in D, gradSize g z := by
  have hi := Spectral.disk_int (gradSize_cont hg)
  have hu : IntegrableOn (fun z => fderiv ℝ g z z) D := Spectral.disk_int ((hg.continuous_fderiv (by simp)).clm_apply continuous_id)
  have hh : ‖∫ z in D, fderiv ℝ g z z‖ ≤ ∫ z in D, gradSize g z := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hu.norm hi ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz'
    exact ((fderiv ℝ g z).le_opNorm z).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp hz').le)
  rw [← abs_of_pos pi_pos,← abs_mul,half_flux hg hz,abs_of_pos pi_pos,← norm_eq_abs]
  unfold Neumann.flux
  rw [integral_add ((Spectral.disk_int hg.continuous).const_mul _) hu,integral_const_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [disk_mean_estimate hg hz]


omit hg in
theorem disk_volume : (volume : Measure ℂ).real D = π := by
  have h := Neumann.integral_flux (f := fun _ => 1) contDiff_const
  simp [Neumann.flux,Real.circleAverage_def] at h
  rw [show π⁻¹ * 2⁻¹ * (2 * π) = 1 by field_simp] at h
  linarith

omit hg in
theorem disk_schwarz (hc : Continuous g) :
    (∫ z in D, g z)^2 ≤ π * ∫ z in D, g z ^ 2 := by
  let m := ∫ z in D, g z
  have hi := Spectral.disk_int hc
  have hj := Spectral.disk_int (hc.pow 2)
  have h : 0 ≤ ∫ z in D, (π ^ 2 * g z ^ 2 - 2 * π * m * g z + m ^ 2) := by
    refine integral_nonneg (fun z => ?_)
    change (0:ℝ) ≤ π ^ 2 * g z ^ 2 - 2 * π * m * g z + m ^ 2
    nlinarith [sq_nonneg (π * g z - m)]
  have hab : IntegrableOn (fun z => π^2 * g z ^ 2 - 2 * π * m * g z) D :=
    (hj.const_mul _).sub (hi.const_mul _)
  rw [integral_add hab (Spectral.disk_int (A := fun _ => m^2) continuous_const),
    integral_sub (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul,disk_volume] at h
  apply le_of_mul_le_mul_left _ pi_pos
  unfold m at h
  linarith

theorem trace_energy (hz : ∀ z : ℂ, z.im ≤ 0 → g z = 0) :
    π * (avg 0 1 g)^2 ≤ (2 * π + 1)^2 * ∫ z in D, gradSize g z ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (half_trace hg hz) 2
  rw [mul_pow,sq_abs,mul_pow] at h
  have k := mul_le_mul_of_nonneg_left (disk_schwarz (gradSize_cont hg)) (sq_nonneg (2*π+1))
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [h,k]

end DiskDet.Semicircle
end
