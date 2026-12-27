import DiskDet.DiameterTruncation
import DiskDet.DiameterPairing

/-! The truncation creates a layer of bounded total mass. A continuous
function vanishing at the circle pairs with this layer in the limit as zero. -/
open Complex MeasureTheory InnerProductSpace Metric Filter Set
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace DiskDet.DiameterGreen
open Sobolev
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


theorem lap_cont {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (Δ g) :=
  continuous_lap (hg.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))

theorem disk_integrable {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f D :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
    ball_subset_closedBall

variable {g F : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hD : ∀ z, 0 < g z ↔ z ∈ D)
  (hF : Continuous F) (hz : ∀ z ∉ D, F z = 0)

include hg in
theorem defect_cont (n : ℕ) : Continuous (defect g n) := by
  have hd : Continuous (deriv (gate n)) :=
    (contDiff_infty_iff_deriv.mp (gate_smooth n)).2.continuous
  have hc (v : ℂ) : Continuous (d v g) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hd.comp hg.continuous).mul (((hc 1).pow 2).add ((hc I).pow 2))

theorem test_total (t : Test) : (∫ z in D, Δ t.val z) = 0 := by
  have h := weakHarmonic_one t
  rw [oneImage,read_plane] at h
  simpa only [one_mul,negativeLap_eq,integral_neg,neg_eq_zero] using h

include hg hD in
theorem defect_total (n : ℕ) : (∫ z in D, defect g n z) ≤ ∫ z in D, |Δ g z| := by
  have h := test_total (compactTest hg hD n)
  change (∫ z in D, Δ (cut n ∘ g) z) = 0 at h
  have hi : IntegrableOn (fun z => gate n (g z) * Δ g z) D := disk_integrable (((gate_smooth n).continuous.comp hg.continuous).mul (lap_cont hg))
  simp_rw [cut_lap hg] at h
  rw [integral_add hi (disk_integrable (defect_cont hg n))] at h
  rw [show (∫ z in D, defect g n z) = -(∫ z in D, gate n (g z) * Δ g z) by linarith,
    ← integral_neg]
  refine integral_mono_ae hi.neg (disk_integrable (lap_cont hg).abs) ?_
  exact ae_of_all _ fun z => by
    change -(gate n (g z) * Δ g z) ≤ _
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_nonneg (gate_range n (g z)).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (gate_range n _).2

include hg hD hF hz in
theorem small_on_layer {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ D, ε ≤ |F z| → defect g n z = 0 := by
  let S := closedBall (0:ℂ) 1 ∩ {z | ε ≤ |F z|}
  have hc : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hF.abs)
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hs hg.continuous.continuousOn
    have hu' : u ∈ D := by
      by_contra hn
      have hx : ε ≤ |F u| := hu.2
      rw [hz _ hn,abs_zero] at hx
      exact he.not_ge hx
    have hp := (hD u).mpr hu'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/g u))] with n hn
    intro z hzd hf
    have h' := hmin (show z ∈ S from ⟨ball_subset_closedBall hzd,hf⟩)
    have ht := ((div_lt_iff₀ hp).mp hn).trans_le
      (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n))
    rw [defect,(gate_one ht).2,zero_mul]
  · exact Eventually.of_forall fun _ z hzd hf =>
      (hs ⟨z,ball_subset_closedBall hzd,hf⟩).elim

include hg hD hF hz in
theorem layer_vanish :
    Tendsto (fun n => ∫ z in D, F z * defect g n z) atTop (𝓝 0) := by
  let C := ∫ z in D, |Δ g z|
  have hc : 0 ≤ C := integral_nonneg fun z => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε he
  let a := ε / (C+1)
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [small_on_layer hg hD hF hz ha] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  calc
    _ ≤ ∫ z in D, a * defect g n z := by
      refine setIntegral_mono_on (disk_integrable (hF.mul (defect_cont hg n))).norm
        ((disk_integrable (defect_cont hg n)).const_mul a) measurableSet_ball ?_
      intro z h
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (defect_pos _ _)]
      rcases le_total a |F z| with h'|h'
      · simp [hn z h h']
      exact mul_le_mul_of_nonneg_right h' (defect_pos _ _)
    _ ≤ a * C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (defect_total hg hD n) ha.le
    _ < a * (C+1) := mul_lt_mul_of_pos_left (by linarith) ha
    _ = ε := div_mul_cancel₀ _ (by positivity)

include hg hD hF hz in
theorem continuous_limit :
    Tendsto (fun n => ∫ z in D, F z * (-(Δ (compactTest hg hD n).val) z)) atTop
      (𝓝 (∫ z in D, F z * (-(Δ g) z))) := by
  have hi (n) : Continuous (fun z => F z * (-(gate n (g z) * Δ g z))) :=
    hF.mul (((gate_smooth n).continuous.comp hg.continuous).mul (lap_cont hg)).neg
  have ht : Tendsto (fun n => ∫ z in D, F z * (-(gate n (g z) * Δ g z))) atTop
      (𝓝 (∫ z in D, F z * (-(Δ g) z))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => |F z| * |Δ g z|)
      (fun n => (hi n).aestronglyMeasurable) (disk_integrable (hF.abs.mul (lap_cont hg).abs))
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_nonneg (gate_range n (g z)).1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (gate_range n _).2) (abs_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with z h
    exact tendsto_const_nhds.congr' ((gate_eventually ((hD z).mpr h)).mono
      fun n hn => by simp [hn.1])
  have h := ht.sub (layer_vanish hg hD hF hz)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_sub (disk_integrable (hi n)) (disk_integrable (hF.mul (defect_cont hg n)))]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change _ = F z * (-Δ (cut n ∘ g) z)
    rw [cut_lap hg]
    ring

end DiskDet.DiameterGreen
