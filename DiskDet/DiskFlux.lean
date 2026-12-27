import DiskDet.NeumannSpace

/-! # A trace identity for the average on the unit circle

Along each ray the area integrand is the derivative of r² f(ru).
This avoids any assumption that a random distribution has a trace.
-/
open MeasureTheory Complex Set Metric InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 750000
noncomputable section
namespace DiskDet.Sobolev.Neumann
open HarmonicMass

open scoped Real

def flux (f : ℂ → ℝ) (z : ℂ) := 2 * f z + fderiv ℝ f z z

theorem flux_cont {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (flux f) :=
  (continuous_const.mul hf.continuous).add
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_id)

private theorem along_ray {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℂ) :
    ∫ r in Ioo (0 : ℝ) 1, r * flux f (r • u) = f u := by
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => s^2 * f (s • u))
      (r * flux f (r • u)) r := by
    have hru : HasDerivAt (fun s : ℝ => s • u) u r := by
      simpa using (hasDerivAt_id' r).smul_const u
    have hfr := ((hf.differentiable (by simp) (r • u)).hasFDerivAt).comp_hasDerivAt r hru
    convert (hasDerivAt_pow 2 r).fun_mul hfr using 1
    rw [flux, map_smul]
    simp
    ring
  have hc : Continuous (fun r : ℝ => r * flux f (r • u)) :=
    continuous_id.mul ((flux_cont hf).comp (continuous_id.smul continuous_const))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  simp

private theorem angle_integral (f : ℂ → ℝ) :
    (∫ θ in Ioo (-π) π, f (circleMap 0 1 θ)) = 2 * π * Real.circleAverage f 0 1 := by
  have hp : Function.Periodic (fun θ => f (circleMap 0 1 θ)) (2 * π) :=
    fun θ => congrArg f (periodic_circleMap 0 1 θ)
  have he := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at he
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π), he, Real.circleAverage_def, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

theorem integral_flux {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ z in D, flux f z) = 2 * π * Real.circleAverage f 0 1 := by
  let S := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let G (p : ℝ × ℝ) := p.1 * flux f (p.1 • circleMap 0 1 p.2)
  have hG : IntegrableOn G S := by
    have hc : Continuous G := continuous_fst.mul ((flux_cont hf).comp
      (continuous_fst.smul ((continuous_circleMap 0 1).comp continuous_snd)))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, S.indicator G p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change p.1 • D.indicator (flux f) (Complex.polarCoord.symm p) = _
      have hpos : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ D ↔ p.1 < 1 := by
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hpos]
      have hs : p ∈ S ↔ p.1 < 1 := ⟨fun h => h.1.2,fun h => ⟨⟨hpos,h⟩,hp.2⟩⟩
      by_cases h : p.1 < 1
      · rw [indicator_of_mem (hmem.mpr h),indicator_of_mem (hs.mpr h),smul_eq_mul]
        have heq : Complex.polarCoord.symm p = p.1 • circleMap 0 1 p.2 := by
          rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin,
            ← Complex.exp_mul_I, circleMap_zero, Complex.real_smul, ofReal_one, one_mul]
        rw [heq]
      · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem (mt hs.mp h),smul_zero]
    _ = ∫ p in S, G p := by
      rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        inter_eq_self_of_subset_right (prod_mono Ioo_subset_Ioi_self (Subset.refl _))]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hG ⊢
      unfold IntegrableOn S at hG
      rw [← Measure.prod_restrict] at hG
      unfold S
      rw [← Measure.prod_restrict,integral_prod_symm G hG]
      simp only [G,along_ray hf]
      exact angle_integral f

end DiskDet.Sobolev.Neumann
