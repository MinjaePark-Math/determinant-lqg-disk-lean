import DiskDet.DiameterLayer
import DiskDet.NeumannSpace

/-! The matching convergence for arbitrary elements of the energy completion.
Density moves the Laplacian to the smooth argument. Only first derivative
convergence is then needed, and convex truncation contracts gradients. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


open Sobolev.Neumann

variable {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hD : ∀ z, 0 < g z ↔ z ∈ D)

theorem disk_pair (t : Test) :
    ⟪gradients t, diskGrad g hg⟫_ℝ =
      ∫ z in D, d 1 t.val z * d 1 g z + d I t.val z * d I g z := by
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [(grad_mem t).coeFn_toLp, diskGrad_ae hg] with z ht he
  change gradients t z = _ at ht
  rw [ht,he]
  by_cases h : z ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h]
    have hi (p : ℂ → ℝ) (v : ℂ) : d v p z = ⟪gradient p z,v⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply).symm
    rw [hi t.val 1,hi g 1,hi t.val I,hi g I]
    simp [Complex.mul_re, mul_comm]
  · simp [h]

theorem area_pairing (u : Plain) (f : ℂ → ℝ) (hf : Continuous f) :
    ⟪u,HarmonicMass.plane f hf⟫_ℝ = ∫ z in D, u z * f z := by
  rw [L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [HarmonicMass.plane_ae f hf] with z hz
  rw [hz,RCLike.inner_apply']
  by_cases h : z ∈ D <;> simp [h]

include hg in
theorem weak_green (u : H0) :
    (∫ z in D, toL2 u z * (-(Δ g) z)) = ⟪factor⁻¹ • u.val,diskGrad g hg⟫_ℝ := by
  let f : ℂ → ℝ := fun z => -(Δ g) z
  have hf : Continuous f := (lap_cont hg).neg
  have H : (fun x => ⟪toL2 x,HarmonicMass.plane f hf⟫_ℝ) =
      fun x : H0 => ⟪factor⁻¹ • x.val,diskGrad g hg⟫_ℝ := by
    apply dense_into.equalizer (by fun_prop) (by fun_prop)
    funext t
    have hv : factor⁻¹ • (into t).val = gradients t :=
      inv_smul_smul₀ factor_pos.ne' (gradients t)
    simp only [Function.comp_apply,toL2_into,← plane_values,hv,HarmonicMass.plane_inner,
      disk_pair hg t]
    have h₂ : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact DirichletEnergy.disk_mode_pairing ((smooth t).of_le h₂) (hg.of_le h₂) (inside t)
  exact (area_pairing (toL2 u) f hf).symm.trans (congrFun H u)

theorem cut_error (n : ℕ) :
    ‖diskGrad (compactTest hg hD n).val (smooth _) - diskGrad g hg‖^2 =
      ∫ z in D, ‖gate n (g z) • gradient g z - gradient g z‖^2 := by
  let t := compactTest hg hD n
  rw [← real_inner_self_eq_norm_sq,L2.inner_def, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (diskGrad t.val (smooth t)) (diskGrad g hg),
    diskGrad_ae (smooth t),diskGrad_ae hg] with z hs ht he
  rw [real_inner_self_eq_norm_sq,hs,Pi.sub_apply,ht,he]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz]
    change ‖gradient (cut n ∘ g) z - gradient g z‖ ^ 2 = _
    rw [cut_grad hg]
  · simp [hz]

theorem cut_grad_limit :
    Tendsto (fun n => diskGrad (compactTest hg hD n).val (smooth _)) atTop (𝓝 (diskGrad g hg)) := by
  have hc := grad_cont hg
  have h : Tendsto (fun n => ‖diskGrad (compactTest hg hD n).val (smooth _) - diskGrad g hg‖^2)
      atTop (𝓝 0) := by
    simp_rw [cut_error hg hD]
    rw [← integral_zero ℂ ℝ (μ := volume.restrict D)]
    apply tendsto_integral_of_dominated_convergence (fun z => ‖gradient g z‖^2) _
      (disk_integrable (hc.norm.pow 2))
    · intro n
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [show gate n (g z) • gradient g z - gradient g z = (gate n (g z)-1) • gradient g z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
      obtain ⟨a,b⟩ := gate_range n (g z)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact tendsto_const_nhds.congr' ((gate_eventually ((hD z).mpr hz)).mono
        fun n hn => by simp [hn.1])
    intro n
    exact (((((gate_smooth n).continuous.comp hg.continuous).smul hc).sub hc).norm.pow 2).aestronglyMeasurable
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem weak_limit (u : H0) :
    Tendsto (fun n => ∫ z in D, toL2 u z * (-(Δ (compactTest hg hD n).val) z)) atTop
      (𝓝 (∫ z in D, toL2 u z * (-(Δ g) z))) := by
  simp_rw [fun n => weak_green (smooth (compactTest hg hD n)) u,weak_green hg u]
  exact tendsto_const_nhds.inner (cut_grad_limit hg hD)

end DiskDet.DiameterGreen
