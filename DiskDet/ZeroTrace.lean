import DiskDet.SobolevDisk

/-! # Smooth functions with zero boundary values belong to the energy closure

Multiply by a smooth radial cutoff of n(1−|z|²). In the transition annulus
the derivative of the cutoff grows at most linearly with n, while the
zero trace and the mean value theorem bound the function by a multiple of
1/n. Dominated convergence gives convergence of the gradients in planar L².
-/

open Filter Topology MeasureTheory InnerProductSpace Metric
open scoped ContDiff RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
noncomputable section
namespace DiskDet.Sobolev.Neumann

private def gap (z : ℂ) := 1 - ‖z‖ ^ 2

private theorem gap_smooth : ContDiff ℝ ∞ gap :=
  contDiff_const.sub (ContDiff.norm_sq ℝ contDiff_id)

private theorem boundary_point (z : ℂ) (hz : z ∈ D) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖z - w‖ ≤ gap z := by
  rw [D, mem_ball_zero_iff] at hz
  by_cases h : z = 0
  · exact ⟨1, norm_one, by simp [gap, h]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos
        (sub_nonpos.mpr (one_le_inv₀ hp |>.mpr hz.le)), neg_sub, sub_mul,
      inv_mul_cancel₀ hp.ne', one_mul]
    unfold gap
    nlinarith

private theorem boundary_bound (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ f z‖ ≤ A) (z : ℂ) (h : z ∈ D) :
    ‖f z‖ ≤ A * gap z := by
  obtain ⟨w,hw,hd⟩ := boundary_point z h
  have hd' := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) hb (mem_closedBall_zero_iff.mpr hw.le)
      (ball_subset_closedBall h)
  rw [hz w hw, sub_zero] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_left hd hA)

private def phase (n : ℕ) (z : ℂ) : ℝ := n * gap z - 1

private theorem phase_smooth (n : ℕ) : ContDiff ℝ ∞ (phase n) :=
  (contDiff_const.mul gap_smooth).sub contDiff_const

private def cutoff (n : ℕ) (z : ℂ) : ℝ := Real.smoothTransition (phase n z)

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  Real.smoothTransition.contDiff.comp (phase_smooth n)

private theorem phase_negative (n : ℕ) {z : ℂ} (hz : z ∉ D) : phase n z < 0 := by
  rw [D, mem_ball_zero_iff, not_lt] at hz
  have hg : gap z ≤ 0 := by unfold gap; nlinarith
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hg).trans_lt
    zero_lt_one)

private def cutTest (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) : Test := by
  refine ⟨fun z => f z * cutoff n z, hf.mul (cutoff_smooth n), ?_⟩
  apply Set.Subset.trans (closure_minimal ?_ (isClosed_le continuous_const
    (phase_smooth n).continuous))
  · intro z hz
    by_contra hn
    exact (phase_negative n hn).not_ge hz
  · intro z hz
    by_contra hn
    apply hz
    change f z * cutoff n z = 0
    rw [cutoff, Real.smoothTransition.zero_iff_nonpos.mpr (le_of_not_ge hn), mul_zero]

private theorem outside (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) {z : ℂ} (hz : z ∉ D) :
    gradient (cutTest f hf n).val z = 0 := by
  unfold gradient
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (inside (cutTest f hf n) h)), map_zero]

private theorem on_inner (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) {n : ℕ} {z : ℂ}
    (hz : 1 < phase n z) : gradient (cutTest f hf n).val z = gradient f z := by
  have he : (cutTest f hf n).val =ᶠ[𝓝 z] f := by
    filter_upwards [((phase_smooth n).continuous.tendsto z).eventually (lt_mem_nhds hz)]
      with w hw
    change f w * Real.smoothTransition (phase n w) = _
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hw), mul_one]
  unfold gradient
  rw [he.fderiv_eq]

private theorem pointwise (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    ∀ᶠ n : ℕ in atTop, gradient (cutTest f hf n).val z = D.indicator (gradient f) z := by
  by_cases h : z ∈ D
  · rw [Set.indicator_of_mem h]
    have hg : 0 < gap z := by
      rw [D, mem_ball_zero_iff] at h
      unfold gap
      nlinarith [norm_nonneg z]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / gap z))]
      with n hn
    apply on_inner
    unfold phase
    linarith [(div_lt_iff₀ hg).mp hn]
  · rw [Set.indicator_of_notMem h]
    exact Eventually.of_forall fun n => outside f hf n h

private theorem grad_eq (f : ℂ → ℝ) (z : ℂ) :
    ‖gradient f z‖ = ‖fderiv ℝ f z‖ := (toDual ℝ ℂ).symm.norm_map _

private theorem bounded_deriv {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (f : α → ℝ) (hf : ContDiff ℝ ∞ f) {s : Set α} (hs : IsCompact s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ A := by
  obtain ⟨A,h⟩ := hs.exists_bound_of_continuousOn (hf.continuous_fderiv (by simp)).continuousOn
  exact ⟨max 0 A, le_max_left _ _, fun z hz => (h z hz).trans (le_max_right _ _)⟩

private theorem cutoff_bound (n : ℕ) (z : ℂ) {B E : ℝ} (he : 0 ≤ E)
    (hB : ‖fderiv ℝ gap z‖ ≤ B)
    (hE : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖fderiv ℝ Real.smoothTransition x‖ ≤ E)
    (hp : phase n z ≤ 1) : ‖fderiv ℝ (cutoff n) z‖ ≤ E * (n * B) := by
  have hder : ‖fderiv ℝ (phase n) z‖ ≤ n * B := by
    unfold phase
    rw [fderiv_sub_const, fderiv_const_mul (gap_smooth.differentiable (by simp) z),
        norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg n)
  have htop : ‖fderiv ℝ Real.smoothTransition (phase n z)‖ ≤ E := by
    by_cases h : 0 ≤ phase n z
    · exact hE _ ⟨h,hp⟩
    have heq : Real.smoothTransition =ᶠ[𝓝 (phase n z)] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge h)] with x hx
      exact Real.smoothTransition.zero_iff_nonpos.mpr (le_of_lt hx)
    rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
    exact he
  change ‖fderiv ℝ (Real.smoothTransition ∘ phase n) z‖ ≤ _
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [fderiv_comp z (ht.differentiable (by simp) _) ((phase_smooth n).differentiable (by simp) _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul htop hder (norm_nonneg _) he)

private theorem error_bound (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    ∃ C : ℝ, ∀ n z, ‖gradient (cutTest f hf n).val z - D.indicator (gradient f) z‖ ≤
      D.indicator (fun _ => C) z := by
  obtain ⟨A,ha,hA⟩ := bounded_deriv f hf (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨B,hb,hB⟩ := bounded_deriv gap gap_smooth (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨E,he,hE⟩ := bounded_deriv Real.smoothTransition Real.smoothTransition.contDiff
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  refine ⟨2 * A * E * B + A + A, ?_⟩
  intro n z
  by_cases h : z ∈ D
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    by_cases hp : 1 < phase n z
    · rw [on_inner f hf hp, sub_self, norm_zero]
      positivity
    have hB' := hB z (ball_subset_closedBall h)
    have hA' := hA z (ball_subset_closedBall h)
    have hc := cutoff_bound n z he hB' hE (le_of_not_gt hp)
    have hfn : ‖f z‖ * n ≤ 2 * A := by
      have hg : (n:ℝ) * gap z ≤ 2 := by unfold phase at hp; linarith
      calc
        _ ≤ A * gap z * n := mul_le_mul_of_nonneg_right
          (boundary_bound f hf hz ha hA z h) (Nat.cast_nonneg n)
        _ = A * ((n:ℝ) * gap z) := by ring
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left hg ha
        _ = _ := mul_comm _ _
    apply (norm_sub_le _ _).trans
    rw [grad_eq, grad_eq]
    apply add_le_add _ hA'
    change ‖fderiv ℝ (fun z => f z * cutoff n z) z‖ ≤ _
    rw [fderiv_fun_mul (hf.differentiable (by simp) z)
      ((cutoff_smooth n).differentiable (by simp) z)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    apply add_le_add
    · calc
        _ ≤ ‖f z‖ * (E * (n * B)) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
        _ = ‖f z‖ * n * E * B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfn he) hb
    · have hco : ‖cutoff n z‖ ≤ 1 := by
        rw [cutoff, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      exact (mul_le_of_le_one_left (norm_nonneg _) hco).trans hA'
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, outside f hf n h,
      sub_self, norm_zero]

private theorem restricted_mem (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) :
    MemLp (D.indicator (gradient f)) 2 volume := by
  have hc : Continuous (gradient f) := (toDual ℝ ℂ).symm.continuous.comp
    (hf.continuous_fderiv (by simp))
  rw [memLp_indicator_iff_restrict measurableSet_ball,
    memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall

private theorem error_tendsto (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    Tendsto (fun n => ∫ z : ℂ, ‖gradient (cutTest f hf n).val z -
      D.indicator (gradient f) z‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := error_bound f hf hz
  have hbound : Integrable (D.indicator (fun _ => C ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const isBounded_ball.measure_lt_top.ne)
  rw [← integral_zero ℂ ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence _ _ hbound
  · intro n
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hC n z) 2
      exact hs.trans_eq (by by_cases h : z ∈ D <;> simp [h])
  · exact ae_of_all _ fun z => tendsto_const_nhds.congr'
      ((pointwise f hf z).mono fun n hn => by simp [hn])
  · intro n
    exact (((grad_mem (cutTest f hf n)).1.sub (restricted_mem f hf).1).norm.pow 2)

/-- The gradient of a smooth function vanishing on the circle, extended by zero
outside the disk, lies in the closed Dirichlet gradient space. -/
theorem zero_trace (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ z : ℂ, ‖z‖ = 1 → f z = 0) :
    ∃ u : Grad, u ∈ G₀.topologicalClosure ∧
      (u : ℂ → ℂ) =ᵐ[volume] D.indicator (gradient f) := by
  let u : Grad := (restricted_mem f hf).toLp _
  have hu : (u : ℂ → ℂ) =ᵐ[volume] D.indicator (gradient f) :=
    (restricted_mem f hf).coeFn_toLp
  have hnorm (n : ℕ) : ‖gradients (cutTest f hf n) - u‖ ^ 2 =
      ∫ z : ℂ, ‖gradient (cutTest f hf n).val z - D.indicator (gradient f) z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (gradients (cutTest f hf n)) u,
      (grad_mem (cutTest f hf n)).coeFn_toLp, hu] with z hsub hgrad hrep
    change gradients (cutTest f hf n) z = _ at hgrad
    rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, hgrad, hrep]
  have ht : Tendsto (fun n => ‖gradients (cutTest f hf n) - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm]
    exact error_tendsto f hf hz
  have hv : Tendsto (fun n => gradients (cutTest f hf n)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt
  refine ⟨u, G₀.isClosed_topologicalClosure.mem_of_tendsto hv ?_, hu⟩
  apply Eventually.of_forall
  intro n
  apply G₀.le_topologicalClosure
  have h : normalized (cutTest f hf n) ∈ G₀ := ⟨_, rfl⟩
  simpa only [normalized, LinearMap.smul_apply, inv_smul_smul₀ factor_pos.ne']
    using G₀.smul_mem factor⁻¹ h

end DiskDet.Sobolev.Neumann

