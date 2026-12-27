import DiskDet.SemicircleMixed

/-! # A common limit of the three exponential covariance kernels

The mixed term uses the average of the harmonic covariance in disk
coordinates. The semicircle term uses both logarithms of the centered
Neumann kernel. The radial term uses the harmonic covariance alone. -/

open MeasureTheory Filter Real Topology
noncomputable section
namespace DiskDet.Semicircle
set_option maxHeartbeats 500000

variable {x y s t a R : ℝ}

theorem correction_bound (hx : |x| ≤ R) : correction x ≤ 2 * R := by
  have h := correction_lip x 0
  have h0 : correction 0 = -log 2 := by simp [correction,pin]
  rw [sub_zero,Complex.norm_real,Real.norm_eq_abs,h0] at h
  linarith only [h,hx,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem paired_upper_trace (hs : 0 < s) (ht : 0 < t) (hne : x ≠ y) :
    paired correction x s y t ≤ traceK x y + 2 * (s+t) := by
  rw [trace_formula hne]
  linarith only [paired_upper correction_cont hs ht hne,le_of_abs_le (correction_error x hs),
    le_of_abs_le (correction_error y ht)]

theorem cross_upper_trace (ht : 0 ≤ t) (ht' : t < 1) (hne : x ≠ y) :
    cross x y t ≤ traceK x y + 2 * log 2 := by
  have h := cross_upper (z := x) (by simp) y (by exact_mod_cast hne) ht ht'
  rw [trace_formula hne]
  rwa [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h

local notation "P" => ℝ × ℝ

def exponential (a : ℝ) (k : P → ℝ) (z : P) := exp (a^2 / 4 * k z)
def majorant (a R : ℝ) (z : P) :=
  exp (a^2 * (R+1)) * |z.1-z.2| ^ (-(a^2/2))

theorem exponential_le {k : P → ℝ} {z : P} (hx : |z.1| ≤ R) (hy : |z.2| ≤ R)
    (hne : z.1 ≠ z.2) (hk : k z ≤ traceK z.1 z.2 + 4) (a : ℝ) :
    ‖exponential a k z‖ ≤ majorant a R z := by
  rw [trace_formula hne] at hk
  have he : k z ≤ -2 * log |z.1-z.2| + 4*(R+1) := by
    linarith only [hk,correction_bound hx,correction_bound hy]
  rw [exponential,Real.norm_of_nonneg (exp_pos _).le,majorant,
    Real.rpow_def_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)),← exp_add,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a^2/4)).trans_eq (by ring)

def boundaryK (z : P) := traceK z.1 z.2
def bothSemi (s t : ℝ) (z : P) := paired correction z.1 s z.2 t
def oneSemi (s t : ℝ) (z : P) := mixed z.1 s z.2 t
def bothRadial (r t : ℝ) (z : P) :=
  HarmonicKernel.K (r * chart z.1) (t * chart z.2)

theorem meas_boundaryK : Measurable boundaryK := by
  unfold boundaryK traceK HarmonicKernel.K chart
  fun_prop

theorem meas_bothSemi (s t : ℝ) : Measurable (bothSemi s t) := by
  unfold bothSemi paired
  apply avg_meas measurable_fst s
  unfold Function.uncurry
  apply avg_meas (measurable_snd.comp measurable_fst) t
  unfold Function.uncurry kernel singular
  have hc := correction_cont.measurable
  fun_prop

theorem meas_oneSemi (s t : ℝ) : Measurable (oneSemi s t) := by
  unfold oneSemi mixed
  apply avg_meas measurable_fst s
  unfold Function.uncurry cross HarmonicKernel.K chart
  fun_prop

theorem meas_bothRadial (r t : ℝ) : Measurable (bothRadial r t) := by
  unfold bothRadial HarmonicKernel.K chart
  fun_prop

def area (R : ℝ) := (segment R).prod (segment R)

def ConvergesL1 (a R : ℝ) (k : ℕ → P → ℝ) : Prop :=
  Integrable (exponential a boundaryK) (area R) ∧
  (∀ᶠ n in atTop, Integrable (exponential a (k n)) (area R)) ∧
  Tendsto (fun n => ∫ z, ‖exponential a (k n) z - exponential a boundaryK z‖ ∂(area R))
    atTop (𝓝 0)

theorem converge (hR : 0 ≤ R) (ha : a^2 < 2) {k : ℕ → P → ℝ}
    (hm : ∀ n, Measurable (k n))
    (hb : ∀ᶠ n in atTop, ∀ z : P, z.1 ≠ z.2 → k n z ≤ traceK z.1 z.2 + 4)
    (hl : ∀ z : P, z.1 ≠ z.2 → Tendsto (fun n => k n z) atTop (𝓝 (boundaryK z))) :
    ConvergesL1 a R k := by
  have hi : Integrable (majorant a R) (area R) :=
    (energy hR (show -1 < -(a^2/2) by linarith)).const_mul _
  have he {f : P → ℝ} (hf : Measurable f) : Measurable (exponential a f) :=
    (measurable_const.mul hf).exp
  have hb' : ∀ᶠ n in atTop, ∀ᵐ z ∂(area R),
      ‖exponential a (k n) z‖ ≤ majorant a R z := by
    filter_upwards [hb] with n hn
    filter_upwards [good_pair R] with z hz
    exact exponential_le hz.1 hz.2.1 hz.2.2 (hn z hz.2.2) a
  have h0 : ∀ᵐ z ∂(area R), ‖exponential a boundaryK z‖ ≤ majorant a R z := by
    filter_upwards [good_pair R] with z hz
    exact exponential_le hz.1 hz.2.1 hz.2.2 (by unfold boundaryK;linarith) a
  refine ⟨hi.mono' (he meas_boundaryK).aestronglyMeasurable h0, hb'.mono
    (fun n hn => hi.mono' (he (hm n)).aestronglyMeasurable hn), ?_⟩
  have hzero : (𝓝 (0:ℝ)) = 𝓝 (∫ _ : P, (0:ℝ) ∂(area R)) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => majorant a R z + majorant a R z)
    (Eventually.of_forall fun n => ((he (hm n)).sub
      (he meas_boundaryK)).norm.aestronglyMeasurable) ?_ (hi.add hi) ?_
  · filter_upwards [hb'] with n hn
    filter_upwards [hn,h0] with z hz hz'
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add hz hz')
  · filter_upwards [good_pair R] with z hz
    have ht : Tendsto (fun n => exponential a (k n) z) atTop (𝓝 (exponential a boundaryK z)) :=
      (tendsto_const_nhds.mul (hl z hz.2.2)).rexp
    simpa only [sub_self,norm_zero] using
      (ht.sub (tendsto_const_nhds (x := exponential a boundaryK z))).norm

variable {u v : ℕ → ℝ}

theorem small (hu : Tendsto u atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ 1 :=
  (hu.eventually self_mem_nhdsWithin).and
    ((tendsto_nhdsWithin_iff.mp hu).1.eventually (ge_mem_nhds zero_lt_one))

theorem near (hv : Tendsto v atTop (𝓝[<] 1)) : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n < 1 :=
  ((tendsto_nhdsWithin_iff.mp hv).1.eventually (le_mem_nhds zero_lt_one)).and
    (hv.eventually self_mem_nhdsWithin)

theorem bothSemi_L1 (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0)) :
    ConvergesL1 a R (fun n => bothSemi (u n) (v n)) := by
  refine converge hR ha (fun n => meas_bothSemi _ _) ?_ (fun z hz => paired_limit hu hv hz)
  filter_upwards [small hu,small hv] with n hn hn'
  intro z hz
  exact (paired_upper_trace hn.1 hn'.1 hz).trans (by linarith [hn.2,hn'.2])

theorem oneSemi_L1 (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[<] 1)) :
    ConvergesL1 a R (fun n => oneSemi (u n) (v n)) := by
  refine converge hR ha (fun n => meas_oneSemi _ _) ?_ (fun z hz => mixed_limit hu hv hz)
  filter_upwards [small hu,near hv] with n hn hn'
  intro z hz
  exact (mixed_upper hn.1 hn'.1 hn'.2 hz).trans
    (by linarith [hn.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

theorem bothRadial_L1 (hR : 0 ≤ R) (ha : a^2 < 2)
    (hu : Tendsto u atTop (𝓝[<] 1)) (hv : Tendsto v atTop (𝓝[<] 1)) :
    ConvergesL1 a R (fun n => bothRadial (u n) (v n)) := by
  refine converge hR ha (fun n => meas_bothRadial _ _) ?_ ?_
  · filter_upwards [near hu,near hv] with n hn hn'
    intro z hz
    rw [bothRadial,radial_pair]
    exact (cross_upper_trace (mul_nonneg hn.1 hn'.1)
      (mul_lt_one_of_nonneg_of_lt_one_left hn.1 hn.2 hn'.2.le) hz).trans
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  · intro z hz
    have ht := (tendsto_nhdsWithin_iff.mp hu).1.mul (tendsto_nhdsWithin_iff.mp hv).1
    rw [one_mul] at ht
    simp only [bothRadial,radial_pair]
    exact cross_limit ht hz

end DiskDet.Semicircle
end
