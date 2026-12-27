import DiskDet.SemicircleProjection

/-! # Regularity and convergence of the harmonic two-point function -/
open MeasureTheory Real Filter Topology Set
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace DiskDet.Semicircle
open HarmonicMass HarmonicKernel
local notation "Pstd" => Loops.coordinateLaw 1
local notation "H" => Lp ℝ 2 Pstd
set_option maxHeartbeats 500000

variable {x y r s a R : ℝ}

theorem mean_cont (hr : 0 < r) : Continuous (fun x => meanVector x r) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold meanVector
  apply tendsto_const_nhds.smul
  have he (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
      ContinuousAt (fun b => arcVector b r θ) x := by
    have hi := arch_pos x hr hθ
    have hc : ContinuousAt (fun b : ℝ => circleMap b r θ) x := by unfold circleMap;fun_prop
    exact (point_cont (chart_lt hi)).comp (f := fun b : ℝ => chart (circleMap b r θ))
      ((chart_cont hi.le).comp (f := fun b : ℝ => circleMap b r θ) hc)
  refine tendsto_integral_filter_of_dominated_convergence (fun θ => ‖arcVector x r θ‖ + 2)
    (Eventually.of_forall fun b => (arcVector_integrable b hr).1) ?_
    ((arcVector_integrable x hr).norm.add (integrable_const _)) ?_
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hh := correction_lip (circleMap b r θ) (circleMap x r θ)
    have hb' : |b-x| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hb
    rw [show circleMap b r θ - circleMap x r θ = ((b-x:ℝ):ℂ) by simp [circleMap],
      Complex.norm_real,Real.norm_eq_abs] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq,arcVector_sq b hr hθ,arcVector_sq x hr hθ]
    linarith only [hh,hb',norm_nonneg (arcVector x r θ)]
  · exact (ae_restrict_mem measurableSet_Ioo).mono he

theorem harmonicPair_cont (hr : 0 < r) (hs : 0 < s) : Continuous (harmonicPair r s) :=
  ((mean_cont hr).comp continuous_fst).inner ((mean_cont hs).comp continuous_snd)

theorem chartK_cont (hne : x ≠ y) :
    ContinuousAt (fun p : ℂ × ℂ => K (chart p.1) (chart p.2)) ((x:ℂ),(y:ℂ)) := by
  have hn : 1 - chart x * conj (chart y) ≠ 0 := by
    have hyy : chart y * conj (chart y) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,chart_real];norm_num
    rw [← hyy,← sub_mul]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (by simp [← norm_ne_zero_iff,chart_real])
    intro h
    have hh := congrArg CayleyKernel.f h
    rw [inverse_chart (by simp),inverse_chart (by simp)] at hh
    exact hne (Complex.ofReal_injective hh.symm)
  have hc : ContinuousAt (fun p : ℂ × ℂ => chart p.1) ((x:ℂ),(y:ℂ)) :=
    (chart_cont (z := x) (by simp)).comp (x := ((x:ℂ),(y:ℂ))) (f := Prod.fst) continuousAt_fst
  have hd : ContinuousAt (fun p : ℂ × ℂ => chart p.2) ((x:ℂ),(y:ℂ)) :=
    (chart_cont (z := y) (by simp)).comp (x := ((x:ℂ),(y:ℂ))) (f := Prod.snd) continuousAt_snd
  have he : ContinuousAt (fun p : ℂ × ℂ => ‖1-chart p.1 * conj (chart p.2)‖)
      ((x:ℂ),(y:ℂ)) := by fun_prop
  exact continuousAt_const.mul (he.log (norm_ne_zero_iff.mpr hn))

theorem avg_interval {f : ℂ → ℝ} (hf : Good x s f) {a b : ℝ}
    (h : ∀ θ ∈ Ioo (0:ℝ) π, f (circleMap x s θ) ∈ Icc a b) :
    avg x s f ∈ Icc a b := by
  have hl := avg_compare (good_const x s a) hf (fun θ ht => (h θ ht).1)
  have hu := avg_compare hf (good_const x s b) (fun θ ht => (h θ ht).2)
  rw [avg_const] at hl hu
  exact ⟨hl,hu⟩

theorem harmonic_interval (hr : 0 < r) (hs : 0 < s) {a b : ℝ}
    (h : ∀ θ ∈ Ioo (0:ℝ) π, ∀ φ ∈ Ioo (0:ℝ) π,
      K (chart (circleMap x r θ)) (chart (circleMap y s φ)) ∈ Icc a b) :
    harmonicPair r s (x,y) ∈ Icc a b := by
  change ⟪meanVector x r, meanVector y s⟫_ℝ ∈ Icc a b
  rw [real_inner_comm,← test_avg _ x hr]
  apply avg_interval (good_test _ x hr)
  intro θ hθ
  rw [test,real_inner_comm,← test_avg _ y hs]
  apply avg_interval (good_test _ y hs)
  intro φ hφ
  rw [test,pointL2_inner (chart_lt (arch_pos x hr hθ)) (chart_lt (arch_pos y hs hφ))]
  exact h θ hθ φ hφ

theorem harmonic_limit {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hv : Tendsto v atTop (𝓝[>] 0)) (hne : x ≠ y) :
    Tendsto (fun n => harmonicPair (u n) (v n) (x,y)) atTop (𝓝 (traceK x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (chartK_cont hne) (ε/2) (by positivity)
  filter_upwards [small hu,small hv,
    (tendsto_nhdsWithin_iff.mp hu).1.eventually (gt_mem_nhds hδ),
    (tendsto_nhdsWithin_iff.mp hv).1.eventually (gt_mem_nhds hδ)] with n hn hn' hs ht
  have h : harmonicPair (u n) (v n) (x,y) ∈ Icc (traceK x y-ε/2) (traceK x y+ε/2) := by
    apply harmonic_interval hn.1 hn'.1
    intro θ _ φ _
    have hb : dist (circleMap x (u n) θ, circleMap y (v n) φ) ((x:ℂ), (y:ℂ)) < δ := by
      rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,radius x θ hn.1,radius y φ hn'.1,max_lt_iff]
      exact ⟨hs,ht⟩
    have hz := hd hb
    simp only [Real.dist_eq,abs_lt] at hz
    unfold traceK
    constructor <;> linarith
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [h.1,h.2]

theorem harmonic_L1 (hR : 0 ≤ R) (ha : a^2 < 2) {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hu' : ∀ n, 0 < u n) (hv' : ∀ n, 0 < v n) :
    ConvergesL1 a R (fun n => harmonicPair (u n) (v n)) := by
  refine converge hR ha (fun n => (harmonicPair_cont (hu' n) (hv' n)).measurable)
    ?_ (fun z hz => harmonic_limit hu hv hz)
  filter_upwards [small hu,small hv] with n hn hn'
  intro z hz
  exact (harmonic_upper z.1 z.2 hn.1 hn'.1).trans
    ((paired_upper_trace hn.1 hn'.1 hz).trans (by linarith [hn.2,hn'.2]))

end DiskDet.Semicircle
end
