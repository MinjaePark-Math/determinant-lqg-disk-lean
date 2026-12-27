import DiskDet.LeadingSpectral

/-! ## DuhamelBarrier -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

theorem sqrt_barrier {f : ℝ → ℝ} {b : ℝ} (ht : 0 < t)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 b)) (hc : ContinuousOn f (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ d ≤ K / Real.sqrt (t-s)) :
    f t ≤ b + 2*K*Real.sqrt t := by
  let g := fun s => f s + 2*K*Real.sqrt (t-s)
  have h (s : ℝ) (hs : s ∈ interior (Ioc 0 t)) :
      ∃ d, HasDerivAt g d s ∧ d ≤ 0 := by
    rw [interior_Ioc] at hs
    obtain ⟨d,hf,h⟩ := hd s hs
    have hp := sub_pos.mpr hs.2
    have he := (((hasDerivAt_id' s).const_sub t).sqrt hp.ne').const_mul (2*K)
    refine ⟨_,hf.add he,?_⟩
    convert sub_nonpos.mpr h using 1
    ring
  have hg : AntitoneOn g (Ioc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (hc.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).sqrt)) ?_ ?_
    · intro s hs
      obtain ⟨_,he,_⟩ := h s hs
      exact he.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_,he,hb⟩ := h s hs
      rwa [he.deriv]
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 (b + 2*K*Real.sqrt t)) := by
    have he : Continuous (fun s : ℝ => 2*K*Real.sqrt (t-s)) := by fun_prop
    simpa only [sub_zero] using hb.add (he.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have he : g t ≤ b + 2*K*Real.sqrt t := by
    apply ge_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs he
    exact hg ⟨hs,he.le⟩ ⟨ht,le_rfl⟩ he.le
  simpa [g] using he

theorem sqrt_control {f : ℝ → ℝ} {b : ℝ} (ht : 0 < t)
    (hb : Tendsto f (𝓝[>] 0) (𝓝 b)) (hc : ContinuousOn f (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt f d s ∧ |d| ≤ K / Real.sqrt (t-s)) :
    |f t - b| ≤ 2*K*Real.sqrt t := by
  have h₁ := sqrt_barrier (K := K) ht hb hc (fun s hs => by
    obtain ⟨d,h,hb⟩ := hd s hs
    exact ⟨d,h,(abs_le.mp hb).2⟩)
  have h₂ := sqrt_barrier (K := K) ht hb.neg hc.neg (fun s hs => by
    obtain ⟨d,h,hb⟩ := hd s hs
    exact ⟨-d,h.neg,neg_le.mp (abs_le.mp hb).1⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelWeight -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

include hσ in
theorem heat_square (ht : 0 < t) (S : Finset ℕ) :
    ∑ i ∈ S, Real.exp (-t * minMax σ i)^2 ≤ heat σ t := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans
    ((h t ht).1.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))
  rw [sq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (minMax_pos hσ i).le))

include hσ in
theorem duhamel_weight (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (ht : 0 < t) (S : Finset ℕ) (r : ℕ → ℝ) (hr : ∑ i ∈ S, (r i)^2 ≤ K) :
    |∑ i ∈ S, Real.exp (-t*minMax σ i) * r i| ≤
      Real.sqrt C * Real.sqrt K / Real.sqrt t := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.exp (-t*minMax σ i)) r
  have hk : 0 ≤ K := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,div_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hC.le,Real.sq_sqrt hk]
  refine he.trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul ((heat_square hσ ht S).trans (h t ht)) hr (by positivity) (by positivity)

theorem duhamel_derivative {a r : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f (r-a*f s) s) :
    HasDerivAt (fun u => Real.exp (-(t-u)*a) * f u) (Real.exp (-(t-s)*a) * r) s := by
  convert ((((hasDerivAt_id' s).const_sub t).neg.mul_const a).exp.mul hf) using 1
  simp only [Pi.neg_apply]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelPartial -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → ℝ} {b : ℕ → ℝ}

include hσ in
theorem duhamel_partial (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (S : Finset ℕ) (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → ℝ, (∀ i, HasDerivAt (a i) (r i - minMax σ i * a i s) s) ∧
      ∑ i ∈ S, (r i)^2 ≤ K) :
    |∑ i ∈ S, (a i t - Real.exp (-t * minMax σ i) * b i)| ≤
      2*(Real.sqrt C * Real.sqrt K)*Real.sqrt t := by
  let F := fun i u => Real.exp (-(t-u)*minMax σ i) * a i u
  have h₀ : Tendsto (fun u => ∑ i ∈ S, F i u) (𝓝[>] 0)
      (𝓝 (∑ i ∈ S, Real.exp (-t*minMax σ i) * b i)) := by
    apply tendsto_finset_sum
    intro i _
    have hf : Continuous (fun s => Real.exp (-(t-s)*minMax σ i)) := by fun_prop
    simpa only [sub_zero] using
      ((hf.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.mul (hb i))
  have h₁ : ContinuousOn (fun u => ∑ i ∈ S, F i u) (Ioc 0 t) :=
    continuousOn_finset_sum _ fun i _ => ContinuousOn.mul (by fun_prop) (hc i)
  have h₂ : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt (fun u => ∑ i ∈ S, F i u) d s ∧
      |d| ≤ Real.sqrt C * Real.sqrt K / Real.sqrt (t-s) := by
    intro s hs
    obtain ⟨r,hr,hk⟩ := hd s hs
    exact ⟨_,HasDerivAt.fun_sum (A := F) (fun i _ => duhamel_derivative (t := t) (hr i)),
      duhamel_weight hσ hC h (sub_pos.mpr hs.2) S r hk⟩
  rw [Finset.sum_sub_distrib]
  simpa only [F,sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul] using sqrt_control ht h₀ h₁ h₂

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelAbsolute -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → ℝ} {b : ℕ → ℝ}

theorem summable_of_abs_sums {f : ℕ → ℝ}
    (h : ∀ S : Finset ℕ, |∑ i ∈ S, f i| ≤ K) : Summable f ∧ |∑' i, f i| ≤ K := by
  have ha : Summable f := by
    apply Summable.of_norm
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := 2*K) ?_
    intro S
    let p := fun i => 0 ≤ f i
    have he : ∑ i ∈ S, ‖f i‖ = (∑ i ∈ S with p i, f i) - ∑ i ∈ S with ¬p i, f i := by
      rw [← Finset.sum_filter_add_sum_filter_not S p (fun i => ‖f i‖), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i hi =>
          (Real.norm_eq_abs _).trans (abs_of_nonneg (Finset.mem_filter.mp hi).2)
      · exact Finset.sum_congr rfl fun i hi =>
          (Real.norm_eq_abs _).trans (abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2))
    rw [he]
    linarith [(abs_le.mp (h (S.filter p))).2, (abs_le.mp (h (S.filter (fun i => ¬p i)))).1]
  exact ⟨ha,le_of_tendsto ha.hasSum.abs (Eventually.of_forall h)⟩

include hσ in
theorem duhamel_trace (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → ℝ, (∀ i, HasDerivAt (a i) (r i - minMax σ i * a i s) s) ∧
      ∀ S : Finset ℕ, ∑ i ∈ S, (r i)^2 ≤ K)
    {T : ℝ} (hs : HasSum (fun i => Real.exp (-t*minMax σ i) * b i) T) :
    Summable (fun i => a i t) ∧
      |(∑' i, a i t) - T| ≤ 2*(Real.sqrt C * Real.sqrt K)*Real.sqrt t := by
  have h₀ (S : Finset ℕ) := duhamel_partial hσ ht hC h S hb hc (K := K) (fun s h' => by
    obtain ⟨r,hr,hk⟩ := hd s h'
    exact ⟨r,hr,hk S⟩)
  obtain ⟨ha,he⟩ := summable_of_abs_sums h₀
  have hh : Summable (fun i => a i t) := by
    simpa only [sub_add_cancel] using ha.add hs.summable
  refine ⟨hh,?_⟩
  rw [← (hh.hasSum.sub hs).tsum_eq]
  exact he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelRows -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

theorem norming_vector (x : Plain) : ∃ v : Plain, ‖v‖ ≤ 1 ∧ ⟪v,x⟫_ℝ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp,by simp [hx]⟩
  have hp := norm_ne_zero_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hp]
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp]

theorem row_residual (r v : ℕ → Plain) (hv : ∀ i, ‖v i‖ ≤ 1) (S : Finset ℕ) :
    ∑ i ∈ S, ⟪v i,r i⟫_ℝ^2 ≤ ∑ i ∈ S, ‖r i‖^2 := by
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hv i))) 2

include hσ in
theorem duhamel_rows (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - minMax σ i • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K)
    (S : Finset ℕ) :
    ∑ i ∈ S, ‖a i t - Real.exp (-t*minMax σ i) • b i‖ ≤
      2*(Real.sqrt C * Real.sqrt K)*Real.sqrt t := by
  choose v hv he using fun i => norming_vector (a i t - Real.exp (-t*minMax σ i) • b i)
  have hh := duhamel_partial hσ ht hC h S (a := fun i u => ⟪v i,a i u⟫_ℝ)
    (b := fun i => ⟪v i,b i⟫_ℝ) (fun i => tendsto_const_nhds.inner (hb i))
    (fun i => continuousOn_const.inner (hc i)) (K := K) (fun s hs => by
      obtain ⟨r,hr,hk⟩ := hd s hs
      refine ⟨fun i => ⟪v i,r i⟫_ℝ,fun i => ?_,(row_residual r v hv S).trans (hk S)⟩
      simpa only [inner_zero_left,add_zero,inner_sub_right,real_inner_smul_right] using
        (hasDerivAt_const s (v i)).inner ℝ (hr i))
  simp only [inner_sub_right,real_inner_smul_right] at he
  simp_rw [he] at hh
  exact (le_abs_self _).trans hh

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelNuclear -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

def rowError (σ : ℂ → ℝ) (a : ℕ → ℝ → Plain) (b : ℕ → Plain) (t : ℝ) (i : ℕ) :=
  a i t - Real.exp (-t*minMax σ i) • b i

include hσ in
theorem duhamel_nuclear (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (b i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - minMax σ i • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K) :
    Summable (fun i => ‖rowError σ a b t i‖) ∧
      ∑' i, ‖rowError σ a b t i‖ ≤ 2*(Real.sqrt C * Real.sqrt K)*Real.sqrt t := by
  have he := duhamel_rows hσ ht hC h hb hc hd
  have ha : Summable (fun i => ‖rowError σ a b t i‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) he
  exact ⟨ha,le_of_tendsto ha.hasSum (Eventually.of_forall he)⟩

include hσ in
theorem rows_summable {M : ℝ} (ht : 0 < t) (hM : ∀ i, ‖b i‖ ≤ M)
    (he : Summable (fun i => ‖rowError σ a b t i‖)) :
    Summable (fun i => ‖a i t‖) := by
  obtain ⟨_,_,h⟩ := geometric_majorant hσ
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => ?_) (he.add ((h t ht).1.mul_right M))
  have hx := norm_add_le (rowError σ a b t i) (Real.exp (-t*minMax σ i) • b i)
  rw [rowError,sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hx
  exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM i) (Real.exp_pos _).le))

def rowTrace (a : ℕ → Plain) := ∑' i, ⟪areaMode hσ i,a i⟫_ℝ

theorem rowTrace_error {T : ℝ}
    (he : Summable (fun i => ‖rowError σ a b t i‖))
    (ht : HasSum (fun i => Real.exp (-t*minMax σ i) * ⟪areaMode hσ i,b i⟫_ℝ) T) :
    |rowTrace hσ (fun i => a i t) - T| ≤ ∑' i, ‖rowError σ a b t i‖ := by
  let e := fun i => ⟪areaMode hσ i,rowError σ a b t i⟫_ℝ
  have hb (i : ℕ) : ‖e i‖ ≤ ‖rowError σ a b t i‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [(area_orthonormal hσ).norm_eq_one,one_mul])
  have hs := Summable.of_norm_bounded he hb
  have h : HasSum (fun i => ⟪areaMode hσ i,a i t⟫_ℝ) ((∑' i, e i)+T) := by
    simpa only [e,rowError,inner_sub_right,real_inner_smul_right,sub_add_cancel] using
      hs.hasSum.add ht
  rw [rowTrace,h.tsum_eq,add_sub_cancel_right,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hb he)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelProbe -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

theorem probeMode_mem (i : ℕ) (hq : ContinuousOn q (closedBall 0 1)) :
    MemLp (fun z => diskProbe q z * areaMode hσ i z) 2 volume := by
  obtain ⟨K,_,hk⟩ := probe_bounded hq
  refine (Lp.memLp (areaMode hσ i)).of_le_mul
    ((probe_meas hq).aestronglyMeasurable.mul (Lp.memLp _).1) (c := K) ?_
  exact ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _)

def probeMode (i : ℕ) : Plain := (probeMode_mem hσ i hq).toLp _

theorem probeMode_ae (i : ℕ) :
    ⇑(probeMode hσ hq i) =ᵐ[volume] fun z => diskProbe q z * areaMode hσ i z :=
  (probeMode_mem hσ i hq).coeFn_toLp

theorem probeMode_bound : ∃ M : ℝ, ∀ i, ‖probeMode hσ hq i‖ ≤ M := by
  obtain ⟨K,_,hk⟩ := probe_bounded hq
  refine ⟨K,fun i => ?_⟩
  have he : ‖probeMode hσ hq i‖ ≤ K * ‖areaMode hσ i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [probeMode_ae hσ hq i] with z hz
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _)
  simpa only [(area_orthonormal hσ).norm_eq_one,mul_one] using he

theorem probeMode_inner (i : ℕ) :
    ⟪areaMode hσ i,probeMode hσ hq i⟫_ℝ = coefficientAt hσ (diskProbe q) i := by
  rw [L2.inner_def,coefficientAt]
  apply integral_congr_ae
  filter_upwards [probeMode_ae hσ hq i] with z hz
  rw [hz,RCLike.inner_apply']
  simp only [conj_trivial]
  ring

theorem probeMode_total (ht : 0 < t) :
    HasSum (fun i => Real.exp (-t*minMax σ i) * ⟪areaMode hσ i,probeMode hσ hq i⟫_ℝ)
      (localHeat hσ q t) := by
  obtain ⟨_,_,hb⟩ := probe_bounded hq
  simp_rw [probeMode_inner]
  rw [← local_probe hσ q]
  exact probe_diagonal hσ (probe_meas hq) hb ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## DuhamelTrace -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

variable {a : ℕ → ℝ → Plain} {b : ℕ → Plain}

variable {q : ℂ → ℝ} (hq : ContinuousOn q (closedBall 0 1))

open Asymptotics

theorem duhamel_local (ht : 0 < t) (hC : 0 < C) (h : ∀ t, 0 < t → heat σ t ≤ C/t)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (probeMode hσ hq i)))
    (hc : ∀ i, ContinuousOn (a i) (Ioc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - minMax σ i • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K) :
    Summable (fun i => ‖a i t‖) ∧
      |rowTrace hσ (fun i => a i t) - localHeat hσ q t| ≤
        2*(Real.sqrt C * Real.sqrt K)*Real.sqrt t := by
  obtain ⟨he,hk⟩ := duhamel_nuclear hσ ht hC h hb hc hd
  obtain ⟨_,hM⟩ := probeMode_bound hσ hq
  exact ⟨rows_summable hσ ht hM he,(rowTrace_error hσ he (probeMode_total hσ hq ht)).trans hk⟩

theorem duhamel_asymptotic {T : ℝ} (hT : 0 < T)
    (hb : ∀ i, Tendsto (a i) (𝓝[>] 0) (𝓝 (probeMode hσ hq i)))
    (hd : ∀ s ∈ Ioo 0 T, ∃ r : ℕ → Plain, (∀ i, HasDerivAt (a i)
      (r i - minMax σ i • a i s) s) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, ‖r i‖^2 ≤ K) :
    (∀ t ∈ Ioo 0 T, Summable (fun i => ‖a i t‖)) ∧
      (fun t => rowTrace hσ (fun i => a i t) - localHeat hσ q t) =O[𝓝[>] 0]
        (fun t : ℝ => t^(1/2:ℝ)) := by
  obtain ⟨B,hB,h⟩ := heat_bound hσ
  have he (t) (ht : t ∈ Ioo 0 T) := duhamel_local hσ hq ht.1 hB (fun t ht => (h t ht).2)
    hb (fun i s hs => by
      obtain ⟨_,hr,_⟩ := hd s ⟨hs.1,hs.2.trans_lt ht.2⟩
      exact (hr i).continuousAt.continuousWithinAt)
    (K := K) (fun s hs => hd s ⟨hs.1,hs.2.trans ht.2⟩)
  refine ⟨fun t ht => (he t ht).1, IsBigO.of_bound (2*(Real.sqrt B*Real.sqrt K)) ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with t ht ht'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (he t ⟨ht,ht'⟩).2

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelColumn -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

include hf in
theorem column_cont (y : ℂ) : Continuous (F y) :=
  hf.comp (continuous_const.prodMk continuous_id)

include hf in
theorem integral_column_cont {A : Set ℂ} (ha : MeasurableSet A) (hd : A ⊆ D) :
    Continuous (fun y => ∫ x in A, F y x) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K,hK⟩ := ((isCompact_closedBall z 1).prod (isCompact_closedBall (0:ℂ) 1)
    ).exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (F := F) (bound := fun _ => K) ?_ ?_
    (integrableOn_const (measure_ne_top_of_subset hd measure_ball_lt_top.ne)) ?_
  · exact Eventually.of_forall fun y => (column_cont hf y).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds z zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem ha] with x hx
    exact hK (y,x) ⟨hy,ball_subset_closedBall (hd hx)⟩
  · exact ae_of_all _ fun x => (hf.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt

def kernelColumn (y : ℂ) : Plain := plane (F y) (column_cont hf y)

theorem column_distance (y z : ℂ) :
    ‖kernelColumn hf y - kernelColumn hf z‖^2 = ∫ x in D, (F y x - F z x)^2 := by
  have he : kernelColumn hf y - kernelColumn hf z =
      plane (fun x => F y x - F z x) ((column_cont hf y).sub (column_cont hf z)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (kernelColumn hf y) (kernelColumn hf z),plane_ae _ (column_cont hf y),
      plane_ae _ (column_cont hf z),plane_ae _ ((column_cont hf y).sub (column_cont hf z))]
      with x hx hy hz he
    rw [hx,kernelColumn,kernelColumn,Pi.sub_apply,hy,hz,he]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,sub_zero]
  rw [he,plane_norm_sq]

theorem kernelColumn_cont : Continuous (kernelColumn hf) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h : Continuous (Function.uncurry (fun y x => (F y x - F z x)^2)) :=
    (hf.sub ((column_cont hf z).comp continuous_snd)).pow 2
  have hc := (integral_column_cont h (show MeasurableSet D from measurableSet_ball)
    (Subset.refl D)).sqrt.tendsto z
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← column_distance hf,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,Real.sqrt_zero] using hc

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelBessel -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

def columnCoord (i : ℕ) (y : ℂ) := ⟪areaMode hσ i,kernelColumn hf y⟫_ℝ

theorem columnCoord_cont (i : ℕ) : Continuous (columnCoord hσ hf i) :=
  continuous_const.inner (kernelColumn_cont hf)

def kernelRow (i : ℕ) : Plain := plane (columnCoord hσ hf i) (columnCoord_cont hσ hf i)

theorem kernelRow_norm (i : ℕ) :
    ‖kernelRow hσ hf i‖^2 = ∫ y in D, (columnCoord hσ hf i y)^2 :=
  plane_norm_sq _ _

theorem kernelRow_bessel (S : Finset ℕ) :
    ∑ i ∈ S, ‖kernelRow hσ hf i‖^2 ≤ ∫ y in D, ∫ x in D, (F y x)^2 := by
  have hi (i : ℕ) : IntegrableOn (fun y => (columnCoord hσ hf i y)^2) D :=
    disk_int ((columnCoord_cont hσ hf i).pow 2)
  have he : (fun y => ∫ x in D, (F y x)^2) = (fun y => ‖kernelColumn hf y‖^2) :=
    funext fun y => (plane_norm_sq (F y) (column_cont hf y)).symm
  simp_rw [kernelRow_norm]
  rw [← integral_finset_sum S (fun i _ => hi i),he]
  apply setIntegral_mono_on (integrable_finset_sum S (fun i _ => hi i))
    (disk_int ((kernelColumn_cont hf).norm.pow 2)) measurableSet_ball
  intro y _
  have h := (area_orthonormal hσ).sum_inner_products_le (s := S) (kernelColumn hf y)
  simpa only [Real.norm_eq_abs,sq_abs] using h

theorem kernelRow_supported (i : ℕ) :
    ∀ᵐ y ∂volume, y ∉ D → kernelRow hσ hf i y = 0 := by
  filter_upwards [plane_ae _ (columnCoord_cont hσ hf i)] with y hy h
  exact hy.trans (indicator_of_notMem h _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelBlock -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

variable {A : Set ℂ} (ha : MeasurableSet A) (hd : A ⊆ D)

include hd in
theorem disk_subset_finite : volume A ≠ ⊤ :=
  measure_ne_top_of_subset hd measure_ball_lt_top.ne

include ha hd in
theorem plane_integral {g : ℂ → ℝ} (hg : Continuous g) :
    (∫ x in A, plane g hg x) = ∫ x in A, g x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (plane_ae g hg), ae_restrict_mem ha] with x hx hx'
  exact hx.trans (indicator_of_mem (hd hx') _)

include hd in
theorem column_integrable : IntegrableOn (kernelColumn hf) A :=
  ((kernelColumn_cont hf).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) 1)).mono_set (hd.trans ball_subset_closedBall)

include ha hd in
theorem block_integral (i : ℕ) :
    (∫ y in A, kernelRow hσ hf i y) =
      ⟪areaMode hσ i,∫ y in A, kernelColumn hf y⟫_ℝ := by
  rw [kernelRow,plane_integral ha hd,← integral_inner (column_integrable hf hd)]
  rfl

include ha hd in
theorem block_formula :
    HasSum (fun i => (∫ x in A, areaMode hσ i x) * (∫ y in A, kernelRow hσ hf i y))
      (∫ y in A, ∫ x in A, F y x) := by
  let v : Plain := indicatorConstLp 2 ha (disk_subset_finite hd) (1:ℝ)
  let w := ∫ y in A, kernelColumn hf y
  have hv : ∀ᵐ x ∂volume, x ∉ D → v x = 0 := by
    filter_upwards [show ⇑v =ᵐ[volume] A.indicator (fun _ => (1:ℝ)) from indicatorConstLp_coeFn] with x hx hx'
    exact hx.trans (indicator_of_notMem (fun h => hx' (hd h)) _)
  have he : (∫ y in A, ∫ x in A, F y x) = ⟪w,v⟫_ℝ := by
    rw [real_inner_comm,← integral_inner (column_integrable hf hd)]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [show ⟪v,kernelColumn hf y⟫_ℝ = _ from
      L2.inner_indicatorConstLp_one ha (disk_subset_finite hd) (kernelColumn hf y)]
    exact (plane_integral ha hd (column_cont hf y)).symm
  rw [he]
  refine ((area_expansion hσ v hv).mapL (innerSL ℝ w)).congr_fun ?_
  intro i
  rw [innerSL_apply,real_inner_smul_right,real_inner_comm (areaMode hσ i) w,
    real_inner_comm v (areaMode hσ i),block_integral hσ hf ha hd]
  rw [show ⟪v,areaMode hσ i⟫_ℝ = _ from
    L2.inner_indicatorConstLp_one ha (disk_subset_finite hd) (areaMode hσ i)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelMean -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

variable {A : Set ℂ} (ha : MeasurableSet A) (hd : A ⊆ D)

include hd in
theorem disk_int_lp (v : Plain) : IntegrableOn (fun x => v x) A :=
  integrableOn_Lp_of_measure_ne_top v (by norm_num) (disk_subset_finite hd)

def cellValue (A : Set ℂ) (v : Plain) :=
  (∫ x in A, v x) / Real.sqrt (volume.real A)

include hd in
theorem cell_square (v : Plain) :
    cellValue A v ^2 ≤ ∫ x in A, (v x)^2 := by
  let m := (∫ x in A, v x) / volume.real A
  by_cases h : volume.real A = 0
  · rw [cellValue,h,Real.sqrt_zero,div_zero,sq,zero_mul]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hi := (disk_int_lp hd v).const_mul (2*m)
  have hj : IntegrableOn (fun x => (v x)^2) A := (Lp.memLp v).integrable_sq.integrableOn
  have hk : IntegrableOn (fun _ : ℂ => m^2) A := integrableOn_const (disk_subset_finite hd)
  have he : 0 ≤ ∫ x in A, ((v x)^2 - 2*m*v x + m^2) :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (v x - m)]
  have hl : IntegrableOn (fun x => (v x)^2 - 2*m*v x) A := hj.sub hi
  rw [integral_add hl hk,integral_sub hj hi,integral_const_mul,setIntegral_const,
    smul_eq_mul] at he
  rw [cellValue,div_pow,Real.sq_sqrt measureReal_nonneg]
  have hx : 2*m*(∫ x in A, v x) - volume.real A*m^2 =
      (∫ x in A, v x)^2/volume.real A := by
    unfold m
    field_simp
    ring
  linarith

theorem plane_square_integral (v : Plain) : (∫ x, (v x)^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

include ha hd in
theorem cell_formula :
    HasSum (fun i => cellValue A (areaMode hσ i) * cellValue A (kernelRow hσ hf i))
      ((∫ y in A, ∫ x in A, F y x)/volume.real A) := by
  have he (i : ℕ) : cellValue A (areaMode hσ i) * cellValue A (kernelRow hσ hf i) =
      ((∫ x in A, areaMode hσ i x) * (∫ y in A, kernelRow hσ hf i y))/volume.real A := by
    rw [cellValue,cellValue,div_mul_div_comm,← sq,Real.sq_sqrt measureReal_nonneg]
  simp_rw [he]
  exact (block_formula hσ hf ha hd).div_const _

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelMesh -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

open Function

variable {δ : ℝ}

structure DiskMesh (δ : ℝ) where
  n : ℕ
  cell : Fin n → Set ℂ
  meas : ∀ i, MeasurableSet (cell i)
  inside : ∀ i, cell i ⊆ D
  disj : Pairwise (Disjoint on cell)
  cover : ⋃ i, cell i = D
  small : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, dist x y < δ

theorem disk_mesh (hδ : 0 < δ) : Nonempty (DiskMesh δ) := by
  classical
  obtain ⟨S,_,hs,hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:ℂ) 1) (half_pos hδ)
  letI := hs.fintype
  let e := (Fintype.equivFin S).symm
  let A := fun i => D ∩ ball (e i).val (δ/2)
  have ha (i) : MeasurableSet (A i) := measurableSet_ball.inter measurableSet_ball
  refine ⟨⟨_,disjointed A,?_,?_,disjoint_disjointed A,?_,?_⟩⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (ha i).inter (MeasurableSet.iInter (fun j =>
      MeasurableSet.iInter fun _ => (ha j).compl))
  · exact fun i => (disjointed_subset A i).trans inter_subset_left
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) ?_
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hc (ball_subset_closedBall hz))
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨i,hz,by rw [hi]; exact h⟩
  · intro i x hx y hy
    have h₁ := mem_ball.mp (disjointed_subset A i hx).2
    have h₂ := mem_ball.mp (disjointed_subset A i hy).2
    linarith [dist_triangle_right x y (e i).val]

variable (P : DiskMesh δ)

theorem mesh_integral {f : ℂ → ℝ} (hi : IntegrableOn f D) :
    (∫ x in D, f x) = ∑ i, ∫ x in P.cell i, f x := by
  have h := integral_biUnion_finset Finset.univ (s := P.cell) (fun i _ => P.meas i)
    (P.disj.set_pairwise _) (fun i _ => hi.mono_set (P.inside i))
  simpa only [Finset.mem_univ,iUnion_true,P.cover] using h

theorem mesh_square (v : Plain) :
    ∑ i, cellValue (P.cell i) v ^2 ≤ ‖v‖^2 := by
  refine (Finset.sum_le_sum fun i _ => cell_square (P.inside i) v).trans ?_
  rw [← mesh_integral P (Lp.memLp v).integrable_sq.integrableOn,← plane_square_integral]
  exact setIntegral_le_integral (Lp.memLp v).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

def meshPair (u v : Plain) := ∑ i, cellValue (P.cell i) u * cellValue (P.cell i) v

theorem mesh_bound (u v : Plain) :
    |meshPair P u v| ≤ ‖u‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => cellValue (P.cell i) u)
    (fun i => cellValue (P.cell i) v)).trans
      (mul_le_mul (mesh_square P u) (mesh_square P v) (by positivity) (by positivity))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelAverage -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

variable {A : Set ℂ} (ha : MeasurableSet A) (hd : A ⊆ D)

variable {v : ℂ → ℝ} {ε : ℝ}

include ha hd in
theorem cell_integrable {g : ℂ → ℝ} (hg : Continuous g) (hv : IntegrableOn v D) :
    IntegrableOn (fun y => g y * v y) A := by
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  exact (hv.mono_set hd).bdd_mul' hg.aestronglyMeasurable
    ((ae_restrict_mem ha).mono fun z hz => h z (ball_subset_closedBall (hd hz)))

def cellTest (A : Set ℂ) (F : ℂ → ℂ → ℝ) (v : ℂ → ℝ) :=
  ∫ y in A, ((∫ x in A, F y x)/volume.real A) * v y

def diagonalTest (F : ℂ → ℂ → ℝ) (v : ℂ → ℝ) (y : ℂ) := F y y * v y

include ha hd hf in
theorem cell_approx (hv : IntegrableOn v D)
    (he : ∀ y ∈ A, ∀ x ∈ A, ‖F y x - F y y‖ ≤ ε) :
    ‖cellTest A F v - ∫ y in A, diagonalTest F v y‖ ≤ ε * ∫ y in A, ‖v y‖ := by
  by_cases hz : volume.real A = 0
  · have h := (measureReal_eq_zero_iff (disk_subset_finite hd)).mp hz
    simp only [cellTest,Measure.restrict_eq_zero.mpr h,integral_zero_measure,sub_zero,norm_zero,mul_zero,le_refl]
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have hi := cell_integrable ha hd ((integral_column_cont hf ha hd).div_const (volume.real A)) hv
  have hj : IntegrableOn (diagonalTest F v) A := cell_integrable ha hd (hf.comp (continuous_id.prodMk continuous_id)) hv
  rw [cellTest,← integral_sub hi hj,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hv.mono_set hd).norm.const_mul ε) ?_
  filter_upwards [ae_restrict_mem ha] with y hy
  change ‖(∫ x in A, F y x)/volume.real A * v y - F y y * v y‖ ≤ _
  rw [← sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hc : IntegrableOn (fun _ : ℂ => F y y) A := integrableOn_const (disk_subset_finite hd)
  have h := norm_setIntegral_le_of_norm_le_const_ae (f := fun x => F y x - F y y)
    (lt_top_iff_ne_top.mpr (disk_subset_finite hd))
    ((ae_restrict_mem ha).mono fun x hx => he y hy x hx)
  rw [integral_sub ((disk_int (column_cont hf y)).mono_set hd) hc,setIntegral_const,smul_eq_mul] at h
  rw [show (∫ x in A, F y x)/volume.real A - F y y =
    ((∫ x in A, F y x)-volume.real A*F y y)/volume.real A by field_simp,
    norm_div,Real.norm_eq_abs (volume.real A),abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelLimit -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

open Function

variable {δ : ℝ}

variable {v : ℂ → ℝ}

def meshTest (P : DiskMesh δ) (F : ℂ → ℂ → ℝ) (v : ℂ → ℝ) :=
  ∑ i, cellTest (P.cell i) F v

def fineMesh (n : ℕ) : DiskMesh (1/((n:ℝ)+1)) :=
  Classical.choice (disk_mesh (by positivity))

include hf in
theorem mesh_approx {ε : ℝ} (hε : 0 < ε) (hv : IntegrableOn v D) :
    ∃ d : ℝ, 0 < d ∧ ∀ {δ : ℝ} (P : DiskMesh δ), δ < d →
      ‖meshTest P F v - ∫ y in D, diagonalTest F v y‖ ≤ ε * ∫ y in D, ‖v y‖ := by
  have hk := isCompact_closedBall (0:ℂ) 1
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hk.prod hk).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨d,hd,fun {δ} P hδ => ?_⟩
  have hi : IntegrableOn (diagonalTest F v) D :=
    cell_integrable (show MeasurableSet D from measurableSet_ball) (Subset.refl D)
      (hf.comp (continuous_id.prodMk continuous_id)) hv
  rw [meshTest,mesh_integral P hi,← Finset.sum_sub_distrib,mesh_integral P hv.norm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    cell_approx hf (P.meas i) (P.inside i) hv ?_)
  intro y hy x hx
  have h₁ := ball_subset_closedBall (P.inside i hy)
  have h₂ := ball_subset_closedBall (P.inside i hx)
  have he : dist (y,x) (y,y) < d := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt hd ((P.small i x hx y hy).trans hδ)
  rw [← dist_eq_norm]
  exact (h (y,x) ⟨h₁,h₂⟩ (y,y) ⟨h₁,h₁⟩ he).le

include hf in
theorem mesh_limit (hv : IntegrableOn v D) :
    Tendsto (fun n => meshTest (fineMesh n) F v) atTop (𝓝 (∫ y in D, diagonalTest F v y)) := by
  let B := ∫ y in D, ‖v y‖
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,h⟩ := mesh_approx hf (show 0 < ε/(B+1) by positivity) hv
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hn
  rw [dist_eq_norm]
  refine (h (fineMesh n) hn).trans_lt ?_
  change ε/(B+1)*B < ε
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RowKernelPair -/
section
open Filter MeasureTheory Set Metric Topology
open scoped InnerProductSpace ENNReal
noncomputable section
namespace DiskDet.Sobolev.DirichletHeat
open FourierTrace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

open scoped FourierTransform ContDiff ComplexConjugate
open InnerProductSpace

variable {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
variable {t s C K : ℝ}

open HarmonicMass
variable {F : ℂ → ℂ → ℝ} (hf : Continuous (Function.uncurry F))

open Function

variable {δ : ℝ}

theorem inner_plane_integral (v : Plain) {g : ℂ → ℝ} (hg : Continuous g) :
    ⟪v,plane g hg⟫_ℝ = ∫ y in D, g y * v y := by
  rw [L2.inner_def,← integral_indicator (show MeasurableSet D from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [plane_ae g hg] with y hy
  rw [RCLike.inner_apply',hy]
  by_cases h : y ∈ D
  · rw [indicator_of_mem h,indicator_of_mem h]
    simp [mul_comm]
  · rw [indicator_of_notMem h,indicator_of_notMem h]
    simp

theorem mesh_pair_test (P : DiskMesh δ) (v : Plain) {g : ℂ → ℝ} (hg : Continuous g) :
    meshPair P v (plane g hg) = meshTest P (fun _ x => g x) (fun y => v y) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [cellValue,cellValue,plane_integral (P.meas i) (P.inside i) hg,cellTest,
      integral_const_mul,div_mul_div_comm,← sq,Real.sq_sqrt measureReal_nonneg]
  ring

theorem mesh_pair_limit (v : Plain) {g : ℂ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => meshPair (fineMesh n) v (plane g hg)) atTop (𝓝 ⟪v,plane g hg⟫_ℝ) := by
  simp_rw [mesh_pair_test,inner_plane_integral]
  exact mesh_limit (F := fun _ x => g x) (hg.comp continuous_snd)
    (disk_int_lp (Subset.refl D) v)

theorem mesh_pair_total (P : DiskMesh δ) :
    HasSum (fun i => meshPair P (areaMode hσ i) (kernelRow hσ hf i))
      (meshTest P F (fun _ => 1)) := by
  unfold meshPair meshTest
  apply hasSum_sum
  intro j _
  simp only [cellTest,mul_one,integral_div]
  exact cell_formula hσ hf (P.meas j) (P.inside j)

theorem kernel_trace_integral (hs : Summable (fun i => ‖kernelRow hσ hf i‖)) :
    rowTrace hσ (kernelRow hσ hf) = ∫ y in D, F y y := by
  have hh (i : ℕ) := mesh_pair_limit (areaMode hσ i) (columnCoord_cont hσ hf i)
  have he : Tendsto (fun n => ∑' i, meshPair (fineMesh n) (areaMode hσ i) (kernelRow hσ hf i))
      atTop (𝓝 (rowTrace hσ (kernelRow hσ hf))) := by
    refine tendsto_tsum_of_dominated_convergence hs hh (Eventually.of_forall fun n i => ?_)
    rw [Real.norm_eq_abs]
    exact (mesh_bound _ _ _).trans_eq (by rw [(area_orthonormal hσ).norm_eq_one,one_mul])
  simp_rw [(mesh_pair_total hσ hf _).tsum_eq] at he
  have hi : IntegrableOn (fun _ : ℂ => (1:ℝ)) D := integrableOn_const measure_ball_lt_top.ne
  have h := mesh_limit hf hi
  simp only [diagonalTest,mul_one] at h
  exact tendsto_nhds_unique he h

end DiskDet.Sobolev.DirichletHeat

end
end
