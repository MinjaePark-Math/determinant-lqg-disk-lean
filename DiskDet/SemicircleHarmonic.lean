import DiskDet.SemicircleMixed
import DiskDet.FreeField

/-! # Semicircle means on the harmonic Fourier noise

The averages use integrals in probability L². Singular endpoints of a
semicircle are null for angular integration. The Dirichlet component of
the GFF still needs a separate trace construction. -/
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open HarmonicKernel HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
set_option maxHeartbeats 480000

variable {z w : ℂ} {x y s r t : ℝ}

theorem k_cont (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ContinuousAt (fun p : ℂ × ℂ => K p.1 p.2) (z,w) := by
  have hn : 1 - z * conj w ≠ 0 := by
    have h : ‖z * conj w‖ < 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw.le
    exact sub_ne_zero.mpr fun he => by rw [← he,norm_one] at h;exact lt_irrefl _ h
  unfold K
  apply continuousAt_const.mul
  have hc : ContinuousAt (fun p : ℂ × ℂ => ‖1-p.1 * conj p.2‖) (z,w) := by fun_prop
  exact hc.log (norm_ne_zero_iff.mpr hn)

theorem point_cont (hz : ‖z‖ < 1) : ContinuousAt pointL2 z := by
  have hv : Tendsto (fun w => K w w) (𝓝 z) (𝓝 (K z z)) :=
    (k_cont hz hz).tendsto.comp (f := fun w : ℂ => (w,w))
      (show Tendsto (fun w : ℂ => (w,w)) (𝓝 z) (𝓝 (z,z)) from
        tendsto_id.prodMk_nhds tendsto_id)
  have hu : Tendsto (fun w => K w z) (𝓝 z) (𝓝 (K z z)) :=
    (k_cont hz hz).tendsto.comp (f := fun w : ℂ => (w,z))
      (show Tendsto (fun w : ℂ => (w,z)) (𝓝 z) (𝓝 (z,z)) from
        tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he : Tendsto (fun w => ‖pointL2 w - pointL2 z‖^2) (𝓝 z) (𝓝 0) := by
    have ht : Tendsto (fun w => K w w - 2*K w z + K z z) (𝓝 z) (𝓝 0) := by
      convert (hv.sub (hu.const_mul 2)).add_const (K z z) using 2
      ring
    apply ht.congr'
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      pointL2_inner hw hw, pointL2_inner hw hz,pointL2_inner hz hz]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using he.sqrt

def arcVector (x s θ : ℝ) : H := pointL2 (chart (circleMap x s θ))

theorem arcVector_cont (x : ℝ) (hs : 0 < s) :
    ContinuousOn (arcVector x s) (Ioo 0 π) := by
  intro θ hθ
  have hi := arch_pos x hs hθ
  exact ((point_cont (chart_lt hi)).comp (f := fun u => chart (circleMap x s u))
    ((chart_cont hi.le).comp (f := circleMap x s) (continuous_circleMap x s).continuousAt)).continuousWithinAt

theorem arcVector_sq (x : ℝ) (hs : 0 < s) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ‖arcVector x s θ‖^2 = 2 * correction (circleMap x s θ)
      - 2 * (log (2*s) + log (sin θ)) := by
  have hi := arch_pos x hs hθ
  have hsθ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [arcVector,← real_inner_self_eq_norm_sq,pointL2_inner (chart_lt hi) (chart_lt hi),
    chart_diag hi]
  simp only [circleMap,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im,← mul_assoc,log_mul (by positivity : 2*s ≠ 0) hsθ.ne']

theorem arcVector_integrable (x : ℝ) (hs : 0 < s) :
    Integrable (arcVector x s) (volume.restrict (Ioo 0 π)) := by
  have hc := (good_cont correction_cont x s).1
  have hl := (intervalIntegrable_log_sin (a := 0) (b := π)).1
  have h : IntegrableOn (fun θ => 1 + (2 * correction (circleMap x s θ) -
      2 * (log (2*s) + log (sin θ)))) (Ioc 0 π) :=
    (integrable_const _).add ((hc.integrable.const_mul _).sub
      (((integrable_const _).add hl.integrable).const_mul _))
  refine (h.mono_set Ioo_subset_Ioc_self).integrable.mono'
    ((arcVector_cont x hs).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [← arcVector_sq x hs hθ]
  nlinarith [sq_nonneg (‖arcVector x s θ‖ - 1)]

def meanVector (x s : ℝ) : H :=
  π⁻¹ • ∫ θ in Ioo 0 π, arcVector x s θ

theorem meanVector_pair (x y : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) :
    ⟪meanVector x s, pointL2 (t*chart y)⟫_ℝ = mixed x s y t := by
  have hty : ‖(t:ℂ)*chart y‖ < 1 := by rwa [radial_norm y ht]
  have hp (v : H) : ⟪v, ∫ θ in Ioo 0 π, arcVector x s θ⟫_ℝ =
      ∫ θ in Ioo 0 π, ⟪v,arcVector x s θ⟫_ℝ :=
    ((innerSL ℝ v).integral_comp_comm (arcVector_integrable x hs)).symm
  rw [meanVector,real_inner_smul_left,real_inner_comm,hp,
    mixed,avg,intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact (real_inner_comm _ _).trans (pointL2_inner (chart_lt (arch_pos x hs hθ)) hty)


open ProbabilityTheory
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw;infer_instance

theorem meanVector_centered (x : ℝ) (hs : 0 < s) :
    (∫ ω, meanVector x s ω ∂Pstd) = 0 := by
  let v : H := (memLp_const (μ := Pstd) (p := 2) (1:ℝ)).toLp (fun _ => 1)
  have hv (u : H) : ⟪v,u⟫_ℝ = ∫ ω, u ω ∂Pstd := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := Pstd) (p := 2) (1:ℝ)).coeFn_toLp] with ω he
    have h : v ω = 1 := he
    simp [h,RCLike.inner_apply]
  have hp : ⟪v, ∫ θ in Ioo 0 π, arcVector x s θ⟫_ℝ =
      ∫ θ in Ioo 0 π, ⟪v,arcVector x s θ⟫_ℝ :=
    ((innerSL ℝ v).integral_comp_comm (arcVector_integrable x hs)).symm
  rw [← hv,meanVector,real_inner_smul_right,hp]
  have hz : (∫ θ in Ioo 0 π, ⟪v,arcVector x s θ⟫_ℝ) = 0 := by
    refine Eq.trans ?_ (integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioo 0 π)))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h := chart_lt (arch_pos x hs hθ)
    rw [hv,arcVector,← integral_congr_ae (field_ae_pointL2 h)]
    exact field_mean h
  rw [hz,mul_zero]

theorem meanVector_cov (x y : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) :
    ProbabilityTheory.covariance (⇑(meanVector x s)) (fun ω => field ω (t*chart y)) Pstd =
      mixed x s y t := by
  have hy : ‖(t:ℂ)*chart y‖ < 1 := by rwa [radial_norm y ht]
  rw [covariance_eq_sub (Lp.memLp _) (point_memLp hy), field_mean hy,mul_zero,sub_zero,
    ← meanVector_pair x y hs ht ht', L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_ae_pointL2 hy] with ω hω
  rw [Pi.mul_apply,hω]
  simp [RCLike.inner_apply,mul_comm]



open Sobolev

def harmonicMean (x s : ℝ) (ω : FreeSample) := meanVector x s ω.2

theorem mean_independent (B : SmoothBasis) (x s : ℝ) :
    IndepFun (freeBulk B) (harmonicMean x s) freeSource :=
  indepFun_prod₀ (Readout.measurable_field id (bulk B.e)).aemeasurable
    (Lp.aestronglyMeasurable (meanVector x s)).aemeasurable

theorem free_mixed (x y : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t < 1) :
    ProbabilityTheory.covariance (harmonicMean x s)
      (fun ω : FreeSample => field ω.2 (t * chart y)) freeSource = mixed x s y t := by
  have hy : ‖(t:ℂ)*chart y‖ < 1 := by rwa [radial_norm y ht]
  have h : MeasurePreserving (@Prod.snd (ℕ → ℝ) (ℕ → ℝ)) freeSource Pstd :=
    measurePreserving_snd
  have h₁ : AEStronglyMeasurable (⇑(meanVector x s)) (freeSource.map
      (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by rw [h.map_eq]; exact Lp.aestronglyMeasurable _
  have h₂ : AEStronglyMeasurable (fun ω => field ω (t * chart y)) (freeSource.map
      (@Prod.snd (ℕ → ℝ) (ℕ → ℝ))) := by rw [h.map_eq]; exact (point_memLp hy).1
  unfold harmonicMean
  rw [← covariance_map_fun h₁ h₂ h.aemeasurable,h.map_eq,meanVector_cov x y hs ht ht']

end DiskDet.Semicircle
end
