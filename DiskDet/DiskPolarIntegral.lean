import DiskDet.DiskFlux

/-! # The disk integral in polar form for continuous functions -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real
open Complex Metric
theorem angular_integral (f : ℂ → ℝ) :
    (∫ θ in Ioo (-π) π, f (circleMap 0 1 θ)) = 2 * π * Real.circleAverage f 0 1 := by
  have hp : Function.Periodic (fun θ => f (circleMap 0 1 θ)) (2 * π) :=
    fun θ => congrArg f (periodic_circleMap 0 1 θ)
  have he := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at he
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π), he, Real.circleAverage_def, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]


theorem disk_polar {g : ℂ → ℝ} (hg : Continuous g) :
    (∫ z in D, g z) = ∫ θ in Ioo (-π) π, ∫ r in Ioo (0:ℝ) 1,
      r * g (r • circleMap 0 1 θ) := by
  let S := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let G (p : ℝ × ℝ) := p.1 * g (p.1 • circleMap 0 1 p.2)
  have hG : IntegrableOn G S := by
    have hc : Continuous G := continuous_fst.mul ((hg).comp
      (continuous_fst.smul ((continuous_circleMap 0 1).comp continuous_snd)))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, S.indicator G p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change p.1 • D.indicator (g) (Complex.polarCoord.symm p) = _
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
        inter_eq_self_of_subset_right (Set.prod_mono Ioo_subset_Ioi_self (Subset.refl _))]
    _ = _ := by
      rw [Measure.volume_eq_prod] at hG ⊢
      unfold IntegrableOn S at hG
      rw [← Measure.prod_restrict] at hG
      unfold S
      rw [← Measure.prod_restrict,integral_prod_symm G hG]

end DiskDet.Sobolev.Spectral

