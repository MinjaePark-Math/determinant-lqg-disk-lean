import DiskDet.CutoffDerivative

/-! # Extension to zero from a bounded derivative in square-root time -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

theorem bounded_right_limit (F : ℝ → ℂ) (G : ℝ → ℂ)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt F (G x) x)
    {K : ℝ} (hK : 0 < K) (hb : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖G x‖ ≤ K) :
    ∃ c : ℂ, Tendsto F (𝓝[>] 0) (𝓝 c) ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ‖F x - c‖ ≤ K*x := by
  obtain ⟨b,hb',he⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hb
  have hdist (x y : ℝ) (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) :
      ‖F x - F y‖ ≤ K * ‖x - y‖ :=
    (convex_Ioo 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r h => (hd r h.1).hasDerivWithinAt) he hy hx
  have hc : Cauchy (map F (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    let δ := min b (ε/K)
    have hδ : 0 < δ := lt_min hb' (div_pos hε hK)
    refine ⟨F '' Ioo 0 δ,image_mem_map ((nhdsGT_basis _).mem_of_mem hδ),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm]
    refine (hdist x y ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
      ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩).trans_lt ?_
    rw [mul_comm,← lt_div_iff₀ hK,Real.norm_eq_abs]
    apply lt_of_lt_of_le _ (min_le_right b _)
    apply abs_lt.mpr
    exact ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  obtain ⟨c,hl⟩ := CompleteSpace.complete hc
  have ht : Tendsto F (𝓝[>] 0) (𝓝 c) := hl
  refine ⟨c,ht,?_⟩
  have hi : Ioo 0 b ∈ 𝓝[>] (0:ℝ) := (nhdsGT_basis _).mem_of_mem hb'
  filter_upwards [hi] with x hx
  apply le_of_tendsto ((tendsto_const_nhds (x := F x)).sub ht).norm
  filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.1)] with y hy hyx
  apply (hdist _ _ hx hy).trans
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (show y < x from hyx))]
  exact mul_le_mul_of_nonneg_left (sub_le_self x hy.1.le) hK.le

theorem square_time_limit (F G : ℝ → ℂ)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun r => F (r^2)) (G x) x)
    {K : ℝ} (hK : 0 < K) (hb : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖G x‖ ≤ K) :
    ∃ c : ℂ, Tendsto F (𝓝[>] 0) (𝓝 c) ∧
      (fun t => F t - c) =O[𝓝[>] 0] (fun t : ℝ => t ^ (1/2:ℝ)) := by
  obtain ⟨c,hl,he⟩ := bounded_right_limit _ G hd hK hb
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact Real.sqrt_pos.2 h
  refine ⟨c,(hl.comp ht).congr' ?_,isBigO_iff.mpr ⟨K,?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with t h
    simp only [Function.comp_apply,Real.sq_sqrt (show 0 ≤ t from le_of_lt h)]
  · filter_upwards [self_mem_nhdsWithin,ht.eventually he] with t h e
    rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    rwa [Real.sq_sqrt (show 0 ≤ t from le_of_lt h)] at e

end DiskDet.Sobolev.Spectral

