import DiskDet.SemicircleCovariance

/-! # Second moment kernels for semicircle regularization

Convergence of the deterministic exponential covariance integrals against
bounded Borel tests on compact boundary intervals. -/

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace DiskDet.Semicircle

variable {R p a : ℝ}

theorem abs_power (h : -1 < p) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t| ^ p) volume u v := by
  have pos (b : ℝ) (hb : 0 ≤ b) :
      IntervalIntegrable (fun t : ℝ => |t| ^ p) volume 0 b := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) h).congr ?_
    rw [uIoc_of_le hb]
    intro t ht
    simp [abs_of_nonneg ht.1.le]
  have all (b : ℝ) : IntervalIntegrable (fun t : ℝ => |t| ^ p) volume 0 b := by
    rcases le_total 0 b with hb|hb
    · exact pos b hb
    · simpa only [sub_zero,zero_sub,neg_neg,abs_neg] using
        (pos (-b) (by linarith)).comp_sub_left 0
  exact (all u).symm.trans (all v)

def segment (R : ℝ) : Measure ℝ := volume.restrict (Ioc (-R) R)

instance segFinite (R : ℝ) : IsFiniteMeasure (segment R) := by
  unfold segment
  infer_instance

theorem seg_bound (R : ℝ) : ∀ᵐ x ∂segment R, |x| ≤ R := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := -R) (b := R))] with x hx
  exact abs_le.mpr ⟨hx.1.le,hx.2⟩

theorem shifted (h : -1 < p) (x R : ℝ) :
    IntervalIntegrable (fun y : ℝ => |x-y| ^ p) volume (-R) R := by
  simpa only [sub_sub_cancel] using (abs_power h (x-(-R)) (x-R)).comp_sub_left x

theorem energy (hR : 0 ≤ R) (h : -1 < p) :
    Integrable (fun z : ℝ × ℝ => |z.1-z.2| ^ p) ((segment R).prod (segment R)) := by
  have hm : Measurable (fun z : ℝ × ℝ => |z.1-z.2| ^ p) := by fun_prop
  have hle : -R ≤ R := by linarith
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x => (shifted h x R).1
  · refine (integrable_const (∫ t in -(2*R)..(2*R), |t| ^ p)).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [seg_bound R] with x hx
    have nn (t : ℝ) : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    simp only [segment,Real.norm_of_nonneg (nn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => nn _),
      ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => |t| ^ p)]
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ nn) (abs_power h _ _)

theorem avg_meas {X : Type*} [MeasurableSpace X] {b : X → ℝ} (hb : Measurable b)
    (r : ℝ) {f : X → ℂ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => avg (b x) r (f x)) := by
  have hm : Measurable (fun p : X × ℝ => f p.1 (circleMap (b p.1) r p.2)) := by
    apply hf.comp (f := fun p : X × ℝ => (p.1,circleMap (b p.1) r p.2))
    unfold circleMap
    fun_prop
  simp only [avg,intervalIntegral.integral_of_le pi_pos.le]
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right'.measurable)

theorem covariance_meas (r s : ℝ) :
    Measurable (fun z : ℝ × ℝ => covariance z.1 r z.2 s) := by
  unfold covariance
  apply avg_meas measurable_fst r
  unfold Function.uncurry
  apply avg_meas (measurable_snd.comp measurable_fst) s
  unfold Function.uncurry CayleyKernel.pinned
  fun_prop

theorem good_pair (R : ℝ) :
    ∀ᵐ z ∂(segment R).prod (segment R), |z.1| ≤ R ∧ |z.2| ≤ R ∧ z.1 ≠ z.2 := by
  have hne : ∀ᵐ z ∂(segment R).prod (segment R), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).2
    exact ae_of_all _ fun x => by rw [ae_iff]; simp [segment]
  filter_upwards [hne, Measure.quasiMeasurePreserving_fst.ae
      (seg_bound R), Measure.quasiMeasurePreserving_snd.ae
      (seg_bound R)] with z h h₁ h₂
  exact ⟨h₁,h₂,h⟩

def wick (a r s : ℝ) (z : ℝ × ℝ) := exp (a^2 / 4 * covariance z.1 r z.2 s)

def wickBoundary (a : ℝ) (z : ℝ × ℝ) := exp (a^2 / 4 * CayleyKernel.pinned z.1 z.2)

theorem wick_meas (a r s : ℝ) : Measurable (wick a r s) :=
  (measurable_const.mul (covariance_meas r s)).exp

theorem wickBoundary_meas (a : ℝ) : Measurable (wickBoundary a) := by
  unfold wickBoundary CayleyKernel.pinned
  fun_prop

theorem wick_limit {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hv : Tendsto v atTop (𝓝[>] 0)) (a : ℝ) {z : ℝ × ℝ} (hne : z.1 ≠ z.2) :
    Tendsto (fun n => wick a (u n) (v n) z) atTop (𝓝 (wickBoundary a z)) :=
  (tendsto_const_nhds.mul (covariance_limit hu hv hne)).rexp

theorem second_integral (hR : 0 ≤ R) (ha : a^2 < 2)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (huv : ∀ n, 0 < u n ∧ 0 < v n ∧ u n + v n ≤ 2)
    (g : ℝ × ℝ → ℝ) (hg : Measurable g) {C : ℝ} (hb : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (fun n => ∫ z, g z * wick a (u n) (v n) z ∂(segment R).prod (segment R))
      atTop (𝓝 (∫ z, g z * wickBoundary a z ∂(segment R).prod (segment R))) := by
  have hi := ((energy hR (show -1 < -(a^2/2) by linarith)).const_mul
    (exp (a^2 * (log (max 1 R) + 1)))).const_mul C
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (hg.mul (wick_meas _ _ _)).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [good_pair R] with z hz
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ wick a (u n) (v n) z from (exp_pos _).le)]
    exact mul_le_mul (hb z)
      (wick_upper a hz.1 hz.2.1 (huv n).1 (huv n).2.1 (huv n).2.2 hz.2.2)
      (exp_pos _).le ((norm_nonneg _).trans (hb z))
  · filter_upwards [good_pair R] with z hz
    exact tendsto_const_nhds.mul (wick_limit hu hv a hz.2.2)


/-- Every pair of positive vanishing scales works. The regularized kernels
converge in L¹ on the entire square, including the shrinking diagonal strip. -/
theorem wick_L1 (hR : 0 ≤ R) (ha : a^2 < 2)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫ z, ‖wick a (u n) (v n) z - wickBoundary a z‖
      ∂(segment R).prod (segment R)) atTop (𝓝 0) := by
  let F := fun n z => wick a (u n) (v n) z
  let B := fun z : ℝ × ℝ => exp (a^2 * (log (max 1 R) + 1)) * |z.1-z.2| ^ (-(a^2/2))
  have hi : Integrable B ((segment R).prod (segment R)) :=
    (energy hR (show -1 < -(a^2/2) by linarith)).const_mul _
  have ht : ∀ᶠ n in atTop, 0 < u n ∧ 0 < v n ∧ u n + v n ≤ 2 := by
    have h : Tendsto (fun n => u n + v n) atTop (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_iff.mp hu).1.add (tendsto_nhdsWithin_iff.mp hv).1
    filter_upwards [hu.eventually self_mem_nhdsWithin,hv.eventually self_mem_nhdsWithin,
      h.eventually (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with n hn hn' hb
    exact ⟨hn,hn',le_of_lt hb⟩
  have hbound (z : ℝ × ℝ) (hz : |z.1| ≤ R ∧ |z.2| ≤ R ∧ z.1 ≠ z.2)
      (n : ℕ) (hn : 0 < u n ∧ 0 < v n ∧ u n + v n ≤ 2) : ‖F n z‖ ≤ B z := by
    rw [Real.norm_of_nonneg (show 0 ≤ F n z from (exp_pos _).le)]
    exact wick_upper a hz.1 hz.2.1 hn.1 hn.2.1 hn.2.2 hz.2.2
  have hzero : (𝓝 (0:ℝ)) = 𝓝 (∫ _ : ℝ × ℝ, (0:ℝ) ∂(segment R).prod (segment R)) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => B z + B z)
    (Eventually.of_forall fun n => ((wick_meas a (u n) (v n)).sub
      (wickBoundary_meas a)).norm.aestronglyMeasurable) ?_ (hi.add hi) ?_
  · filter_upwards [ht] with n hn
    filter_upwards [good_pair R] with z hz
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add (hbound z hz n hn) ?_)
    exact le_of_tendsto (wick_limit hu hv a hz.2.2).norm
      (ht.mono fun m hm => hbound z hz m hm)
  · filter_upwards [good_pair R] with z hz
    simpa only [sub_self,norm_zero] using
      ((wick_limit hu hv a hz.2.2).sub (tendsto_const_nhds (x := wickBoundary a z))).norm

end DiskDet.Semicircle
end
