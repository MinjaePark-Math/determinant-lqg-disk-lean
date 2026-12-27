import DiskDet.MetricComparison

/-! # Comparison of the full heat traces by finite layers -/
open Filter MeasureTheory Set Topology Asymptotics
open scoped ContDiff
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000
noncomputable section
namespace DiskDet.Sobolev.Spectral

open scoped Real RealInnerProductSpace
variable {σ τ : ℂ → ℝ} {hσ : ContDiff ℝ ∞ σ} {hτ : ContDiff ℝ ∞ τ}
  (S : System hσ) (T : System hτ)

private theorem layer_comparison {s u : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ r : ℝ, (s.filter (fun i => r ∈ Ioc 0 (f i))).card ≤
      (u.filter (fun i => r ∈ Ioc 0 (g i))).card) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ u, g i := by
  let χ (b : ℝ) := (Ioc 0 b).indicator (1 : ℝ → ℝ)
  have hi (b : ℝ) : Integrable (χ b) := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)
  have he (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (w : Finset ℕ) :
      (∫ r, ∑ i ∈ w, χ (v i) r) = ∑ i ∈ w, v i := by
    rw [integral_finset_sum _ (fun i _ => hi (v i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [show χ (v i) = (Ioc 0 (v i)).indicator (1 : ℝ → ℝ) from rfl,
      integral_indicator_one measurableSet_Ioc,Real.volume_real_Ioc,sub_zero,max_eq_left (hv i)]
  rw [← he f hf s,← he g hg u]
  apply integral_mono (integrable_finset_sum _ fun i _ => hi (f i))
    (integrable_finset_sum _ fun i _ => hi (g i))
  intro r
  simp only [χ,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]
  exact_mod_cast h r

theorem System.heat_compare {b t : ℝ} (h : ∀ z ∈ D, σ z ≤ τ z + b) (ht : 0 < t) :
    S.heat t ≤ T.heat (t / Real.exp (2*b)) := by
  let c := Real.exp (2*b)
  have hc : 0 < c := Real.exp_pos _
  have ht' := (T.heat_series (div_pos ht hc))
  apply (S.heat_series ht).summable.tsum_le_of_sum_le
  intro s
  rcases s.eq_empty_or_nonempty with e | ne
  · rw [e,Finset.sum_empty]
    exact ht'.nonneg fun _ => (Real.exp_pos _).le
  obtain ⟨j,_,hj⟩ := s.exists_max_image S.eigen ne
  let u := T.window (c * S.eigen j)
  apply le_trans _ (ht'.summable.sum_le_tsum u (fun _ _ => (Real.exp_pos _).le))
  apply layer_comparison (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  intro r
  let w := s.filter (fun i => r ∈ Ioc 0 (Real.exp (-S.eigen i*t)))
  change w.card ≤ _
  rcases w.eq_empty_or_nonempty with e | ne'
  · rw [e,Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨k,hk,hk'⟩ := w.exists_max_image S.eigen ne'
  obtain ⟨hks,hr,hkr⟩ := Finset.mem_filter.mp hk
  refine (S.compare_count T h (S.pos k) w hk').trans (Finset.card_le_card ?_)
  intro i hi
  have hle : T.eigen i ≤ c * S.eigen k := T.mem_window.mp hi
  refine Finset.mem_filter.mpr ⟨T.mem_window.mpr (hle.trans
    (mul_le_mul_of_nonneg_left (hj k hks) hc.le)),hr,hkr.trans (Real.exp_le_exp.mpr ?_)⟩
  change -S.eigen k*t ≤ -T.eigen i*(t/c)
  field_simp
  linarith

end DiskDet.Sobolev.Spectral

