import DiskDet.RecoverySubcriticalCircle
import DiskDet.CircleProcessLaw
import DiskDet.DiskChartGroup

/-! ## RadialPalmLaw -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdCircleProcessLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountCircleProcessLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Biasing by the exponential of the field at one interior point
inserts the regularized power kernel into the entire radial mass. -/

open CircleSupport
local instance palmNonempty : Nonempty B := ⟨point 0⟩

def palmMass (a r t : ℝ) (w : B) (x : Ω) :=
  ∫ z, kernel a (r*t) (w,z) * approx a t z x ∂mCircle

theorem palm_meas (a r t : ℝ) (w : B) : Measurable (palmMass a r t w) := by
  have hm : Measurable (fun p : B × Ω => kernel a (r*t) (w,p.1) * approx a t p.1 p.2) := by
    have h := ((measurable_kernel a (r*t)).comp
      ((measurable_const (a := w)).prodMk (measurable_fst (β := Ω)))).mul
        (measurable_approx a t)
    simp only [Function.comp_def] at h
    exact h
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem raw_meas (a t : ℝ) : Measurable (mass mCircle a t) :=
  (measurable_approx a t).stronglyMeasurable.integral_prod_left'.measurable

theorem obs_ray_cont {t : ℝ} (ht : t ∈ Irad) {x : Ω} (hx : x ∉ exceptional) :
    Continuous (fun z => obs (ray t z) x) := by
  refine (radial_continuous ht x).congr ?_
  intro z
  exact (radial_eq hx ht z).trans (obs_eq hx (ray_lt ht z)).symm

theorem kernel_cont {s : ℝ} (hs : s ∈ Irad) (a : ℝ) (w : B) :
    Continuous (fun z => kernel a s (w,z)) := by
  have hn (z : B) : ‖z.val - (s:ℂ)*w.val‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    have e := congrArg norm h
    rw [z.property,radial_norm hs.1] at e
    exact hs.2.ne e.symm
  simp only [kernel]
  fun_prop (disch := exact hn)

theorem prod_rad {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) : r*t ∈ Irad :=
  ⟨mul_nonneg hr.1 ht.1,(mul_le_of_le_one_left ht.1 hr.2.le).trans_lt ht.2⟩

theorem palm_density (a r t : ℝ) (z w : B) (x y : Ω)
    (he : obs (ray t z) x - a/2 * K (ray t z) (ray r w) = obs (ray t z) y) :
    approx a t z x = kernel a (r*t) (w,z) * approx a t z y := by
  rw [kernel_symm (ray r w) (ray t z), K,ray,ray,chord] at he
  change weight a _ (obs (ray t z) x) = _ * weight a _ (obs (ray t z) y)
  rw [ray,← he,weight,weight,kernel,← Real.exp_add]
  congr 1
  ring

theorem palm_law {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ) (w : B) :
    ((Pstd).withDensity (bias a (ray r w))).map (mass mCircle a t) =
      (Pstd).map (palmMass a r t w) := by
  let z := fun i => ray t (denseSeq B i)
  have h := process_tilt z (fun _ => ray_lt ht _) (ray_lt hr w) a
  refine process_equal (measurable_pi_lambda _ fun _ => (obs_meas _).sub measurable_const)
    (measurable_pi_lambda _ fun _ => obs_meas _) (raw_meas a t) (palm_meas a r t w) h
    (measurableSet_toMeasurable Pstd _).compl
    ((withDensity_absolutelyContinuous _ _).ae_le regular_ae) regular_ae ?_
  intro x hx y hy he
  have hK : Continuous (fun p => K (ray t p) (ray r w)) := by
    have hne (p : B) : ‖1 - ray t p * conj (ray r w)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro e
      have hh := congrArg norm e
      rw [norm_one,norm_mul,Complex.norm_conj,ray,ray,radial_norm ht.1,radial_norm hr.1] at hh
      exact (prod_rad ht hr).2.ne hh.symm
    unfold K
    refine continuous_const.mul (Continuous.log ?_ hne)
    unfold ray
    fun_prop
  have hh := (denseRange_denseSeq B).equalizer
    ((obs_ray_cont ht hx).sub ((continuous_const (y := a/2)).mul hK)) (obs_ray_cont ht hy) he
  exact integral_congr_ae (ae_of_all _ fun p => palm_density a r t p w x y (congrFun hh p))

theorem approx_cont {t : ℝ} (ht : t ∈ Irad) (a : ℝ) {x : Ω} (hx : x ∉ exceptional) :
    Continuous (fun z => approx a t z x) := by
  refine (W_continuous a ht x).congr ?_
  intro z
  simp only [W,radial,if_neg hx,time,approx]

theorem palm_rotation {r t : ℝ} (hr : r ∈ Irad) (ht : t ∈ Irad) (a : ℝ) (v w : B) :
    (Pstd).map (palmMass a r t v) = (Pstd).map (palmMass a r t w) := by
  obtain ⟨u,rfl⟩ := transitive_rotate w v
  let z := fun i => ray t (denseSeq B i)
  have h := process_rotate u z (fun i => ray_lt ht _)
  refine obs_equal (measurable_pi_lambda _ fun _ => obs_meas _)
    (measurable_pi_lambda _ fun _ => obs_meas _) (palm_meas a r t _) (palm_meas a r t w)
      h regular_ae ?_
  intro x hx y hy he
  have rot (p : B) : ray t (rotate u p) = u.val*ray t p := by unfold ray rotate;dsimp;ring
  have h₁ : Continuous (fun p => obs (u.val*ray t p) x) := by
    simp_rw [← rot]
    exact (obs_ray_cont ht hx).comp (continuous_rotate u)
  have hh := (denseRange_denseSeq B).equalizer h₁ (obs_ray_cont ht hy) he
  unfold palmMass
  rw [← circle_integral_rotate u ((kernel_cont (prod_rad hr ht) a (rotate u w)).mul
    (approx_cont ht a hx))]
  apply integral_congr_ae
  filter_upwards with p
  have e : kernel a (r*t) (rotate u w,rotate u p) = kernel a (r*t) (w,p) := by
    have hsub : (rotate u p).val - ((r*t : ℝ) : ℂ)*(rotate u w).val =
        u.val*(p.val - ((r*t : ℝ) : ℂ)*w.val) := by unfold rotate;dsimp;ring
    unfold kernel
    simp only [hsub,norm_mul,u.property,one_mul]
  rw [e]
  change _ * weight a _ (obs (ray t (rotate u p)) x) = _ * weight a _ (obs (ray t p) y)
  rw [rot,congrFun hh p]

end DiskDet.TripleAction

end
end

/-! ## SubcriticalSupport -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubcriticalCircle : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubcriticalCircle : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Non-degeneracy on each open arc by L¹ convergence and the
finite-mode deletion zero-one law. -/
local instance supportCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

include ha hb in
theorem sub_restrict (s : Set B) :
    Integrable (major a) ((mCircle.restrict s).prod (mCircle.restrict s)) := by
  rw [Measure.prod_restrict]
  exact (major_integrable ha hb).restrict

def sub_setMass (s : Set B) :=
  (subcritical_L1 (mCircle.restrict s) ha hb (sub_restrict ha hb s)).choose

theorem sub_setMean (s : Set B) :
    (∫ x, sub_setMass ha hb s x ∂Pstd) = mCircle.real s := by
  obtain ⟨u,hr,hl⟩ := radii_exist
  have h := (subcritical_L1 (mCircle.restrict s) ha hb (sub_restrict ha hb s)).choose_spec u hr hl
  have ht : Tendsto (fun n => ∫ x, rawOne (mCircle.restrict s) a (u n) (hr n) x ∂Pstd)
      atTop (𝓝 (∫ x, sub_setMass ha hb s x ∂Pstd)) :=
    continuous_integral.continuousAt.tendsto.comp h
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simp only [rawOne]
  rw [integral_congr_ae (mass_int (mCircle.restrict s) a (hr n)).coeFn_toL1,
    mean_mass _ a (hr n),measureReal_def,measureReal_def,Measure.restrict_apply_univ]

theorem positive_one (μ : Measure B) [IsFiniteMeasure μ] (a : ℝ)
    (v : ℕ → ℝ) (hv : ∀ k, v k ∈ Set.Ico (0 : ℝ) 1)
    (Y : Lp ℝ 1 Pstd) (hmean : 0 < ∫ x, Y x ∂Pstd)
    (hl : ∀ᵐ x ∂Pstd, Tendsto (fun k => mass μ a (v k) x) atTop (𝓝 (Y x))) :
    ∀ᵐ x ∂Pstd, 0 < Y x := by
  rcases zero_one μ a v hv Y hl with h | h
  · have hn : ∀ᵐ x ∂Pstd, Y x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp h
    filter_upwards [hl, hn] with x hx hne
    exact lt_of_le_of_ne (ge_of_tendsto' hx (fun k =>
      integral_nonneg (fun z => (Real.exp_pos _).le))) (Ne.symm hne)
  · have hm : MeasurableSet {x | Y x = 0} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable Y).measurable measurable_const
    have h0 : ∀ᵐ x ∂Pstd, Y x = 0 :=
      (ae_iff_measure_eq hm.nullMeasurableSet).mpr (h.trans measure_univ.symm)
    have he : (∫ x, Y x ∂Pstd) = 0 := by
      rw [integral_congr_ae (show ⇑Y =ᵐ[Pstd] fun _ => 0 from h0)]
      simp
    exact False.elim (hmean.ne' he)


theorem sub_setMass_positive (s : Set B) (hs : 0 < mCircle.real s) :
    ∀ᵐ x ∂Pstd, 0 < sub_setMass ha hb s x := by
  obtain ⟨u,hr,hl⟩ := radii_exist
  have h := (subcritical_L1 (mCircle.restrict s) ha hb (sub_restrict ha hb s)).choose_spec u hr hl
  obtain ⟨w,_,hw⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  apply positive_one (mCircle.restrict s) a (u ∘ w) (fun n => hr (w n)) _ ((sub_setMean ha hb s).symm ▸ hs)
  filter_upwards [hw,ae_all_iff.mpr fun n =>
    (mass_int (mCircle.restrict s) a (hr n)).coeFn_toL1] with x hx he
  exact hx.congr' (Eventually.of_forall fun n => he (w n))

theorem sub_closed_lower (s : Set B) (hs : IsClosed s) :
    ∀ᵐ x ∂Pstd, ENNReal.ofReal (sub_setMass ha hb s x) ≤ (sub_limit ha hb x : Measure B) s := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  obtain ⟨v,hv,he⟩ := sub_converges ha hb u hu lu id strictMono_id
  have h := (subcritical_L1 (mCircle.restrict s) ha hb (sub_restrict ha hb s)).choose_spec (u ∘ v) (fun n => hu (v n)) (lu.comp hv.tendsto_atTop)
  obtain ⟨w,hw,hw'⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [regular_ae,he,hw',ae_all_iff.mpr fun n =>
    (mass_int (mCircle.restrict s) a (hu n)).coeFn_toL1] with x hx hl ht heq
  have hm : Tendsto (fun n => mass (mCircle.restrict s) a (u (v (w n))) x) atTop
      (𝓝 (sub_setMass ha hb s x)) :=
    ht.congr' (Eventually.of_forall fun n => heq (v (w n)))
  have hwk : Tendsto (fun n => cutoff a (u (v (w n))) (hu (v (w n))) x) atTop (𝓝 (sub_limit ha hb x)) :=
    hl.comp hw.tendsto_atTop
  have H := FiniteMeasure.limsup_measure_closed_le_of_tendsto hwk hs
  simp_rw [fun n => cutoff_apply a (hu (v (w n))) s hs.measurableSet hx] at H
  exact (ENNReal.tendsto_ofReal hm).limsup_eq.ge.trans H

theorem sub_positive_open {U : Set B} (ho : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂Pstd, 0 < (sub_limit ha hb x : Measure B) U := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hp : 0 < mCircle.real (Metric.closedBall z δ) :=
    (open_length Metric.isOpen_ball ⟨z,Metric.mem_ball_self hδ⟩).trans_le
      (measureReal_mono Metric.ball_subset_closedBall)
  filter_upwards [sub_closed_lower ha hb _ Metric.isClosed_closedBall, sub_setMass_positive ha hb _ hp] with x hx h
  exact (ENNReal.ofReal_pos.mpr h).trans_le (hx.trans (measure_mono hd))

theorem sub_full_support : ∀ᵐ x ∂Pstd, (sub_limit ha hb x : Measure B).IsOpenPosMeasure := by
  obtain ⟨b,hbc,hem,hB⟩ := exists_countable_basis B
  have hall : ∀ᵐ x ∂Pstd, ∀ U ∈ b, 0 < (sub_limit ha hb x : Measure B) U :=
    (ae_ball_iff hbc).mpr fun U hu =>
      sub_positive_open ha hb (hB.isOpen hu) (Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact hem hu))
  filter_upwards [hall] with x hx
  constructor
  rintro U ho ⟨z,hz⟩
  obtain ⟨V,hv,_,hvu⟩ := hB.exists_subset_of_mem_open hz ho
  exact ((hx V hv).trans_le (measure_mono hvu)).ne'


include ha hb in
theorem sub_support_chaos : FullSupportChaos Pstd mCircle radial a := by
  let v := fun n : ℕ => 1 - 1 / (((n+1 : ℕ) : ℝ) + 1)
  have hvp (n : ℕ) : 0 < v n := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by simp; positivity))
  have hv (n : ℕ) : v n ∈ Irad :=
    ⟨(hvp n).le, sub_lt_self _ (by positivity)⟩
  have hl : Tendsto v atTop (𝓝 1) := by
    simpa [v,Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k,hk,h⟩ := sub_converges ha hb v hv hl id strictMono_id
  refine ⟨fun n => time (v (k n)), v ∘ k, fun n => cutoff a (v (k n)) (hv (k n)),
    sub_limit ha hb, (time_tendsto hv hl).comp hk.tendsto_atTop, ?_, fun _ _ => rfl, h, sub_full_support ha hb⟩
  intro n
  have hp : 0 < 1 - (v (k n))^2 := by nlinarith [(hvp (k n)),(hv (k n)).2]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith [sq_nonneg (v (k n))])),
    hvp _,(hv _).2,?_⟩
  simp [time,Real.exp_log hp]



end DiskDet.TripleAction

end
end

/-! ## SubcriticalIntensity -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubcriticalSupport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubcriticalSupport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Evaluation and mean measure of the subcritical circle chaos. -/
open RadialWeak
local instance intCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sub_setLimit (s : Set B) (v : ℕ → ℝ) (hv : ∀ n, v n ∈ Irad) (hl : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => rawOne (mCircle.restrict s) a (v n) (hv n)) atTop (𝓝 (sub_setMass ha hb s)) :=
  (subcritical_L1 (mCircle.restrict s) ha hb (sub_restrict ha hb s)).choose_spec v hv hl

theorem sub_setMass_union {s t : Set B} (hd : Disjoint s t) (ht : MeasurableSet t) :
    sub_setMass ha hb (s ∪ t) = sub_setMass ha hb s + sub_setMass ha hb t := by
  obtain ⟨u, hu, lu⟩ := radii_exist
  let A := fun (S : Set B) (i : ℕ) =>
    rawOne (mCircle.restrict S) a (u i) (hu i)
  have hl (S : Set B) : Tendsto (A S) atTop (𝓝 (sub_setMass ha hb S)) :=
    (sub_setLimit ha hb S) u hu lu
  apply tendsto_nhds_unique (hl (s ∪ t))
  refine ((hl s).add (hl t)).congr' (Eventually.of_forall ?_)
  intro i
  have he (S : Set B) : ⇑(A S i) =ᵐ[Pstd] mass (mCircle.restrict S) a (u i) :=
    (mass_int (mCircle.restrict S) a (hu i)).coeFn_toL1
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A s i) (A t i), he s, he t, he (s ∪ t),
    (integrable_approx mCircle a (hu i)).prod_left_ae] with x h hs ht' hu' hi
  rw [h, Pi.add_apply, hs, ht', hu']
  exact (setIntegral_union hd ht hi.integrableOn hi.integrableOn).symm

theorem sub_mass_nonneg (s : Set B) : ∀ᵐ x ∂Pstd, 0 ≤ sub_setMass ha hb s x := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  have hl := (sub_setLimit ha hb s) u hu lu
  obtain ⟨k,_,hk⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  filter_upwards [hk, ae_all_iff.mpr fun n =>
    (mass_int (mCircle.restrict s) a (hu n)).coeFn_toL1] with x hx he
  apply ge_of_tendsto' hx
  intro n
  change 0 ≤ (mass_int (mCircle.restrict s) a (hu (k n))).toL1 _ x
  rw [he (k n)]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem sub_total_mass :
    ∀ᵐ x ∂Pstd, (sub_limit ha hb x : Measure B).real Set.univ = sub_setMass ha hb Set.univ x := by
  obtain ⟨u,hu,lu⟩ := radii_exist
  obtain ⟨v,hv,he⟩ := sub_converges ha hb u hu lu id strictMono_id
  have h := (sub_setLimit ha hb Set.univ) (u ∘ v) (fun n => hu (v n))
    (lu.comp hv.tendsto_atTop)
  obtain ⟨w,hw,hw'⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [regular_ae,he,hw',ae_all_iff.mpr fun n =>
    (mass_int (mCircle.restrict Set.univ) a (hu n)).coeFn_toL1] with x hx hl ht heq
  have hm : Tendsto (fun n => mass (mCircle.restrict Set.univ) a (u (v (w n))) x) atTop
      (𝓝 (sub_setMass ha hb Set.univ x)) :=
    ht.congr' (Eventually.of_forall fun n => heq (v (w n)))
  have hwk : Tendsto (fun n => cutoff a (u (v (w n))) (hu (v (w n))) x) atTop (𝓝 (sub_limit ha hb x)) :=
    hl.comp hw.tendsto_atTop
  have hval : Tendsto (fun n => value (cutoff a (u (v (w n))) (hu (v (w n))) x) (test 0))
      atTop (𝓝 (value (sub_limit ha hb x) (test 0))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hwk
      (BoundedContinuousFunction.mkOfCompact (test 0))
  rw [value_zero] at hval
  apply tendsto_nhds_unique hval
  refine hm.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [value_zero, Measure.real, cutoff_apply a _ _ MeasurableSet.univ hx,
    ENNReal.toReal_ofReal (show 0 ≤ mass (mCircle.restrict Set.univ) a (u (v (w n))) x from
      integral_nonneg (fun _ => (Real.exp_pos _).le))]

theorem sub_mass_split {s t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    ∀ᵐ x ∂Pstd, sub_setMass ha hb s x = sub_setMass ha hb t x + sub_setMass ha hb (s \ t) x := by
  have he : sub_setMass ha hb s = sub_setMass ha hb t + sub_setMass ha hb (s \ t) :=
    (congrArg (sub_setMass ha hb) (Set.union_diff_cancel h)).symm.trans
      (sub_setMass_union ha hb Set.disjoint_sdiff_right (hs.diff ht))
  rw [he]
  exact Lp.coeFn_add _ _

theorem sub_borel_lower (s : Set B) (hs : MeasurableSet s) :
    ∀ᵐ x ∂Pstd, sub_setMass ha hb s x ≤ (sub_limit ha hb x : Measure B).real s := by
  let d := fun x => max (sub_setMass ha hb s x - (sub_limit ha hb x : Measure B).real s) 0
  have hm : Measurable (fun x => (sub_limit ha hb x : Measure B).real s) :=
    ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (sub_measurable_limit ha hb))).ennreal_toReal
  have hd : Measurable d :=
    (((Lp.stronglyMeasurable (sub_setMass ha hb s)).measurable.sub hm).max measurable_const)
  have hi : Integrable d Pstd := by
    apply ((Lp.memLp (sub_setMass ha hb s)).integrable (by norm_num)).mono' hd.aestronglyMeasurable
    filter_upwards [sub_mass_nonneg ha hb s] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ d x from le_max_right _ _)]
    exact max_le (sub_le_self _ measureReal_nonneg) hx
  have hn (x) : 0 ≤ d x := le_max_right _ _
  have hz : (∫ x, d x ∂Pstd) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    by_contra! hpos
    obtain ⟨F,hF,hc,hlt⟩ := hs.exists_isClosed_diff_lt (measure_ne_top mCircle s)
      (ENNReal.ofReal_pos.mpr hpos).ne'
    have he : (∫ x, sub_setMass ha hb (s \ F) x ∂Pstd) = mCircle.real (s \ F) :=
      (sub_setMean ha hb (s \ F))
    have hu : (∫ x, d x ∂Pstd) ≤ (∫ x, sub_setMass ha hb (s \ F) x ∂Pstd) := by
      apply integral_mono_ae hi ((Lp.memLp _).integrable (by norm_num))
      filter_upwards [sub_mass_split ha hb hs hc.measurableSet hF, sub_closed_lower ha hb F hc,
        sub_mass_nonneg ha hb (s \ F)] with x hx hlow hnn
      have hle : sub_setMass ha hb F x ≤ (sub_limit ha hb x : Measure B).real s :=
        ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlow).trans (measureReal_mono hF)
      exact max_le (by linarith) hnn
    rw [he] at hu
    exact (ENNReal.toReal_lt_of_lt_ofReal hlt).not_ge hu
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp hz] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (show d x ≤ 0 from hx.le))

/-- On every fixed Borel set, the random measure realizes the L¹ set mass. -/
theorem sub_evaluation (s : Set B) (hs : MeasurableSet s) :
    (fun x => (sub_limit ha hb x : Measure B).real s) =ᵐ[Pstd] ⇑(sub_setMass ha hb s) := by
  filter_upwards [sub_total_mass ha hb, sub_borel_lower ha hb s hs, sub_borel_lower ha hb sᶜ hs.compl,
    sub_mass_split ha hb MeasurableSet.univ hs (Set.subset_univ _)] with x ht hl hc hd
  rw [measureReal_compl hs] at hc
  rw [Set.compl_eq_univ_diff] at hc
  linarith

theorem sub_limit_meas : Measurable (fun x => (sub_limit ha hb x : Measure B)) :=
  measurable_subtype_coe.comp (sub_measurable_limit ha hb)

/-- The sub_intensity of the limiting measure is normalized arclength. -/
theorem sub_intensity : (Pstd).bind (fun x => (sub_limit ha hb x : Measure B)) = mCircle := by
  ext s hs
  rw [Measure.bind_apply hs (sub_limit_meas ha hb).aemeasurable]
  have he : (∫ x, sub_setMass ha hb s x ∂Pstd) = mCircle.real s :=
    (sub_setMean ha hb s)
  have h := ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (sub_setMass ha hb s)).integrable (by norm_num)) (sub_mass_nonneg ha hb s)
  rw [he, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  refine Eq.trans (lintegral_congr_ae ?_) h.symm
  filter_upwards [sub_evaluation ha hb s hs] with x hx
  rw [← hx, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]


end DiskDet.TripleAction

end
end

/-! ## MarkConcentration -/
section
/-! # A truncated chaos cannot concentrate at a random boundary mark

The mark can depend arbitrarily on the Gaussian observations. Only
their marginal law enters the near-diagonal estimate.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local instance bCountW : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : X → Ω} {ξ : X → B}

def nearW (f : X → Ω) (ξ : X → B) (a : ℝ) (N n : ℕ) (x : X) (z : B) :=
  if ‖(ξ x).val - z.val‖ ≤ Real.exp (-(N:ℝ))/2 then truncW a N n (f x) z else 0

theorem nearW_meas (hf : Measurable f) (hx : Measurable ξ) (a : ℝ) (N n : ℕ) :
    Measurable (Function.uncurry (nearW f ξ a N n)) := by
  have hm : Measurable (fun x : X × B => ‖(ξ x.1).val - x.2.val‖) :=
    ((measurable_subtype_coe.comp (hx.comp measurable_fst)).sub
      (measurable_subtype_coe.comp measurable_snd)).norm
  exact Measurable.ite (measurableSet_le hm measurable_const)
    ((trunc_meas a N n).comp (hf.prodMap measurable_id)) measurable_const

theorem pair_near (hf : MeasurePreserving f P Pstd) (ξ : X → B)
    {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n) (z w : B) (h : w ≠ z) :
    (∫⁻ x, nearW f ξ a N n x z * nearW f ξ a N n x w ∂P) ≤ nearKernel a N (z,w) := by
  by_cases hd : ‖w.val - z.val‖ ≤ Real.exp (-(N:ℝ))
  · simp only [nearKernel,if_pos hd]
    have hm := (slice_meas (trunc_meas a N n) z).mul (slice_meas (trunc_meas a N n) w)
    refine le_trans ?_ ((hf.lintegral_comp hm).le.trans (pair_trunc ha hu hn z w h hd))
    apply lintegral_mono
    intro x
    simp only [nearW]
    split_ifs <;> simp
  · have he (x : X) : nearW f ξ a N n x z * nearW f ξ a N n x w = 0 := by
      have he' := norm_sub_le_norm_sub_add_norm_sub w.val (ξ x).val z.val
      rw [norm_sub_rev w.val (ξ x).val] at he'
      unfold nearW
      split_ifs <;> first | linarith | simp
    simp_rw [he]
    simp

def nearMass (f : X → Ω) (ξ : X → B) (a : ℝ) (N n : ℕ) (x : X) :=
  ∫⁻ z, nearW f ξ a N n x z ∂mCircle

theorem sq_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {F : X → Y → ℝ≥0∞} (hm : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂μ) * (∫⁻ y, F x y ∂μ) ∂P) =
      ∫⁻ p, ∫⁻ x, F x p.1 * F x p.2 ∂P ∂μ.prod μ := by
  let U := fun (x : X) (p : Y × Y) => F x p.1 * F x p.2
  have hU : Measurable (Function.uncurry U) :=
    (hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hm.comp (measurable_fst.prodMk measurable_snd.snd))
  have he (x : X) : (∫⁻ y, F x y ∂μ) * (∫⁻ y, F x y ∂μ) =
      ∫⁻ p, U x p ∂μ.prod μ := by
    have hF : Measurable (F x) := hm.comp measurable_prodMk_left
    have hv : Measurable (U x) := hU.comp measurable_prodMk_left
    rw [lintegral_prod _ hv.aemeasurable]
    change (∫⁻ z, F x z ∂μ) * (∫⁻ z, F x z ∂μ) =
      ∫⁻ z, ∫⁻ w, F x z * F x w ∂μ ∂μ
    simp_rw [lintegral_const_mul _ hF,lintegral_mul_const _ hF]
  simp_rw [he]
  rw [lintegral_lintegral_swap hU.aemeasurable]

theorem near_sq (hf : MeasurePreserving f P Pstd) (hx : Measurable ξ)
    {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n) :
    (∫⁻ x, nearMass f ξ a N n x * nearMass f ξ a N n x ∂P) ≤ energy a N := by
  let F := nearW f ξ a N n
  have hm : Measurable (Function.uncurry F) := nearW_meas hf.measurable hx _ _ _
  rw [show nearMass f ξ a N n = (fun x => ∫⁻ z, F x z ∂mCircle) from rfl,
    sq_integral mCircle hm]
  exact lintegral_mono_ae ((offDiagonal mCircle).mono fun p hp =>
    pair_near hf ξ ha hu hn p.1 p.2 hp)

theorem enn_quad (x : ℝ≥0∞) : x ≤ x*x + ENNReal.ofReal (1/4) := by
  by_cases h : x = ∞
  · simp [h]
  lift x to ℝ≥0 using h
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg ((x:ℝ) - 1/2)]

theorem near_mean (hf : MeasurePreserving f P Pstd) (hx : Measurable ξ)
    {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n) :
    (∫⁻ x, nearMass f ξ a N n x ∂P) ≤ energy a N + ENNReal.ofReal (1/4) := by
  have hm : Measurable (nearMass f ξ a N n) :=
    (nearW_meas hf.measurable hx a N n).lintegral_prod_right
  refine le_trans (lintegral_mono (fun x => enn_quad (nearMass f ξ a N n x))) ?_
  rw [lintegral_add_left (hm.mul hm),lintegral_const,measure_univ,mul_one]
  exact add_le_add (near_sq hf hx ha hu hn) le_rfl
end DiskDet.TripleAction

end
end

/-! ## RadialSmallBalls -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdMarkConcentration : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountMarkConcentration : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! The error and close-pair mass dominate the mass of any sufficiently
small ball simultaneously, with no choice of a random center. -/

def lost (a : ℝ) (N n : ℕ) (x : Ω) :=
  ∫⁻ z, Wt a n x z - truncW a N n x z ∂mCircle

def nearby (a : ℝ) (N n : ℕ) (x : Ω) (p : B × B) :=
  if ‖p.2.val - p.1.val‖ ≤ Real.exp (-(N:ℝ)) then
    truncW a N n x p.1 * truncW a N n x p.2 else 0

def chargeError (a : ℝ) (N n : ℕ) (x : Ω) :=
  lost a N n x + ∫⁻ p, nearby a N n x p ∂mCircle.prod mCircle

theorem nearby_meas (a : ℝ) (N n : ℕ) :
    Measurable (Function.uncurry (nearby a N n)) :=
  Measurable.ite (measurable_snd (close_meas N))
    (((trunc_meas a N n).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((trunc_meas a N n).comp (measurable_fst.prodMk measurable_snd.snd))) measurable_const

theorem lost_meas (a : ℝ) (N n : ℕ) : Measurable (lost a N n) :=
  ((wt_meas a n).sub (trunc_meas a N n)).lintegral_prod_right

theorem error_meas (a : ℝ) (N n : ℕ) : Measurable (chargeError a N n) :=
  (lost_meas a N n).add (nearby_meas a N n).lintegral_prod_right

theorem lost_bound {a : ℝ} (ha : 0 < a) (hu : a < 2) (N n : ℕ) :
    (∫⁻ x, lost a N n x ∂Pstd) ≤ tailLoss a N := by
  have hm : Measurable (fun p : Ω × B => Wt a n p.1 p.2 - truncW a N n p.1 p.2) :=
    (wt_meas a n).sub (trunc_meas a N n)
  unfold lost
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine le_trans (b := ∫⁻ _ : B, tailLoss a N ∂mCircle) ?_ (by simp)
  apply lintegral_mono
  intro z
  have ht : (∫⁻ x, truncW a N n x z ∂Pstd) ≠ ∞ :=
    ne_of_lt ((lintegral_mono (fun x => trunc_le a N n x z)).trans_lt
      ((mean_Wt a n z).trans_lt ENNReal.one_lt_top))
  dsimp only
  rw [lintegral_sub (slice_meas (trunc_meas a N n) z) ht
    (ae_of_all _ fun x => trunc_le a N n x z),mean_Wt,tsub_le_iff_right,add_comm]
  exact mean_trunc ha hu N n z

theorem error_mean {a : ℝ} (ha : 0 < a) (hu : a < 2) {N n : ℕ} (hn : N ≤ n) :
    (∫⁻ x, chargeError a N n x ∂Pstd) ≤ tailLoss a N + energy a N := by
  unfold chargeError
  rw [lintegral_add_left (lost_meas ..),lintegral_lintegral_swap (nearby_meas a N n).aemeasurable]
  refine add_le_add (lost_bound ha hu N n) (lintegral_mono_ae ?_)
  filter_upwards [offDiagonal mCircle] with p hp
  unfold nearby nearKernel
  by_cases hd : ‖p.2.val - p.1.val‖ ≤ Real.exp (-(N:ℝ))
  · simp only [if_pos hd]
    exact pair_trunc ha hu hn p.1 p.2 hp hd
  simp [hd]

theorem small_ball_sq (a : ℝ) (N n : ℕ) (x : Ω) (z : B) :
    nearMass id (fun _ => z) a N n x * nearMass id (fun _ => z) a N n x ≤
      ∫⁻ p, nearby a N n x p ∂mCircle.prod mCircle := by
  let F := nearW (id : Ω → Ω) (fun _ => z) a N n x
  have hf : Measurable F := by
    have h := (nearW_meas (f := id) (ξ := fun _ : Ω => z) measurable_id measurable_const a N n).comp
      (measurable_prodMk_left (x := x))
    simp only [Function.comp_def,Function.uncurry] at h
    exact h
  have hm : Measurable (fun p : B × B => F p.1 * F p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have he : (∫⁻ p : B × B, F p.1 * F p.2 ∂mCircle.prod mCircle) =
      (∫⁻ y, F y ∂mCircle) * (∫⁻ y, F y ∂mCircle) := by
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [lintegral_const_mul _ hf,lintegral_mul_const _ hf]
  refine he.symm.le.trans (lintegral_mono ?_)
  rintro ⟨v,w⟩
  have h := norm_sub_le_norm_sub_add_norm_sub w.val z.val v.val
  rw [norm_sub_rev w.val z.val] at h
  simp only [F,nearW,nearby,id_eq]
  split_ifs <;> first | linarith | simp

theorem ball_error (a : ℝ) (N n : ℕ) (x : Ω) (z : B) :
    (cutoff a (radiusAt n) ⟨r_nonneg n,r_lt n⟩ x : Measure B)
      (ball z (Real.exp (-(N:ℝ))/2)) ≤
      lost a N n x + nearMass id (fun _ => z) a N n x := by
  let U := ball z (Real.exp (-(N:ℝ))/2)
  let f := fun w => Wt a n x w - truncW a N n x w
  have hm : Measurable f := by
    have h := ((wt_meas a n).sub (trunc_meas a N n)).comp (measurable_prodMk_left (x := x))
    simp only [Function.comp_def,Function.uncurry] at h
    exact h
  change (mCircle.withDensity (fun y => ENNReal.ofReal (W a (radiusAt n) x y))) U ≤
    (∫⁻ y, f y ∂mCircle) + ∫⁻ y, nearW id (fun _ => z) a N n x y ∂mCircle
  rw [withDensity_apply _ isOpen_ball.measurableSet,← lintegral_indicator isOpen_ball.measurableSet,
    ← lintegral_add_left hm]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ U
  · have hd : ‖z.val - w.val‖ ≤ Real.exp (-(N:ℝ))/2 := by
      rw [norm_sub_rev,← dist_eq_norm]
      exact (mem_ball.mp hw).le
    have he : time (radiusAt n) = n := by rw [time,r_time,Real.log_exp,neg_neg]
    rw [indicator_of_mem hw]
    simp only [nearW,if_pos hd,id_eq,f,tsub_add_cancel_of_le (trunc_le a N n x w),W,he]
    exact le_rfl
  · rw [indicator_of_notMem hw]; exact zero_le _

end DiskDet.TripleAction

end
end

/-! ## SubcriticalDiffuse -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubcriticalIntensity : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubcriticalIntensity : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Exclusion of random atoms without second moments of the untruncated
law. The error variable works for all centers on a single event. -/

theorem open_eventual {μ : FiniteMeasure B} {ν : ℕ → FiniteMeasure B}
    (h : Tendsto ν atTop (𝓝 μ)) {U : Set B} (ho : IsOpen U)
    {c : ℝ≥0∞} (hc : c < (μ : Measure B) U) :
    ∀ᶠ n in atTop, c < (ν n : Measure B) U := by
  have he : c + (μ : Measure B) Uᶜ < (μ : Measure B) univ := by
    rw [← measure_add_measure_compl ho.measurableSet]
    rw [add_comm c,add_comm ((μ : Measure B) U)]
    exact ENNReal.add_lt_add_left (measure_ne_top _ _) hc
  obtain ⟨b,hb,hc',hh,hlt⟩ := ENNReal.exists_add_lt_of_add_lt he
  have ht : Tendsto (fun n => (ν n : Measure B) univ) atTop (𝓝 ((μ : Measure B) univ)) := by
    simp_rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.continuous_coe.tendsto _ |>.comp h.mass
  have hl := FiniteMeasure.limsup_measure_closed_le_of_tendsto h ho.isClosed_compl
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hh),
    ht.eventually (lt_mem_nhds hlt)] with n hn hm
  by_contra! hu
  rw [← measure_add_measure_compl ho.measurableSet] at hm
  exact hm.not_ge (add_le_add (hu.trans hb.le) hn.le)

def errLim (a : ℝ) (k : ℕ → ℕ) (N : ℕ) (x : Ω) :=
  liminf (fun i => chargeError a N (k i) x) atTop

theorem errLim_zero {a : ℝ} (ha : 0 < a) (hb : a < 2) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∀ᵐ x ∂Pstd, liminf (fun N => errLim a k N x) atTop = 0 := by
  have hm (N : ℕ) : Measurable (errLim a k N) :=
    Measurable.liminf fun i => error_meas a N (k i)
  have he (N : ℕ) : (∫⁻ x, errLim a k N x ∂Pstd) ≤ tailLoss a N + energy a N := by
    refine (lintegral_liminf_le (fun i => error_meas a N (k i))).trans ?_
    refine le_trans (b := liminf (fun _ : ℕ => tailLoss a N + energy a N) atTop)
      (liminf_le_liminf ?_) (by rw [liminf_const])
    filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop N)] with i hi
    exact error_mean ha hb hi
  have h := (tail_zero ha hb).add (energy_zero ha hb)
  rw [zero_add] at h
  have ht := (lintegral_liminf_le hm).trans (liminf_le_liminf (Eventually.of_forall he))
  rw [h.liminf_eq] at ht
  exact (lintegral_eq_zero_iff (Measurable.liminf hm)).mp (nonpos_iff_eq_zero.mp ht)

theorem radius_limit : Tendsto radiusAt atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa only [sub_zero,Real.sqrt_one] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub ht).sqrt

theorem sub_atomless {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, NoAtoms (sub_limit ha hb x : Measure B) := by
  obtain ⟨k,hk,h⟩ := sub_converges ha hb radiusAt (fun n => ⟨r_nonneg n,r_lt n⟩)
    radius_limit id strictMono_id
  filter_upwards [h,errLim_zero ha hb hk] with x hx he
  constructor
  intro z
  by_contra hh
  have hp : (0:ℝ≥0∞) + 0 < (sub_limit ha hb x : Measure B) {z} := by
    rw [zero_add]; exact pos_iff_ne_zero.mpr hh
  obtain ⟨u,hu,v,hv,huv⟩ := ENNReal.exists_add_lt_of_add_lt hp
  have hl : min u (v*v) ≤ liminf (fun N => errLim a k N x) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    apply Eventually.of_forall
    intro N
    have hball : u+v < (sub_limit ha hb x : Measure B) (ball z (Real.exp (-(N:ℝ))/2)) := huv.trans_le (measure_mono (singleton_subset_iff.mpr
      (mem_ball_self (half_pos (Real.exp_pos (-(N:ℝ)))))))
    unfold errLim
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [open_eventual hx isOpen_ball hball] with i hi
    have H := hi.trans_le (ball_error a N (k i) x z)
    unfold chargeError
    by_cases h₁ : u ≤ lost a N (k i) x
    · exact (min_le_left _ _).trans (h₁.trans le_self_add)
    have h₂ : v ≤ nearMass id (fun _ => z) a N (k i) x := by
      by_contra! hv'
      exact H.not_ge (add_le_add (lt_of_not_ge h₁).le hv'.le)
    exact (min_le_right _ _).trans (((mul_le_mul' h₂ h₂).trans
      (small_ball_sq a N (k i) x z)).trans le_add_self)
  rw [he] at hl
  exact (lt_min hu (pos_iff_ne_zero.mpr (mul_ne_zero hv.ne' hv.ne'))).not_ge hl

end DiskDet.TripleAction

end
end

/-! ## MarkedBallDecay -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdSubcriticalDiffuse : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountSubcriticalDiffuse : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Decay of the mass near a fixed marked point. We estimate mass
after subtracting the Gaussian value at the scale of the ball. -/
open Real

def cap (j : ℕ) (w : B) := {z : B | ‖z.val-w.val‖ ≤ exp (-(j:ℝ))}
theorem cap_meas (j : ℕ) (w : B) : MeasurableSet (cap j w) :=
  measurableSet_le (by fun_prop) measurable_const

def compensate (a : ℝ) (w : B) (j : ℕ) (x : Ω) :=
  ENNReal.ofReal (exp (-(a/2) * obs (pt j w) x))

theorem comp_meas (a : ℝ) (w : B) (j : ℕ) : Measurable (compensate a w j) :=
  (measurable_const.mul (obs_meas _)).exp.ennreal_ofReal

theorem coarse_price (a : ℝ) {n j : ℕ} (hj : j ≤ n)
    (w z : B) (hz : z ∈ cap j w) :
    (∫⁻ x, compensate a w j x * Wt a n x z ∂Pstd) ≤
      ENNReal.ofReal (exp (a^2 - a^2/4*j)) := by
  have h := exp_three (pt_lt j w) (pt_lt n z) (pt_lt n z)
    (-(a/2)) (a/2) 0 (-(a^2*n/4))
  refine le_trans ?_ (h.le.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae] with x hx
    rw [compensate,Wt,level_eq _ _ hx,obs_eq hx (pt_lt _ _),weight,
      ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
    exact le_of_eq (by congr 2;ring)
  · apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    rw [pt_diag,pt_diag,kernel_symm (pt n z) (pt j w)]
    have hK := K_ge_time hj z w (by rw [norm_sub_rev];exact hz)
    linarith [mul_le_mul_of_nonneg_left hK (sq_nonneg a)]

theorem mass_price (a : ℝ) {n j : ℕ} (hj : j ≤ n) (w : B) :
    (∫⁻ x, compensate a w j x *
      ENNReal.ofReal (mass (mCircle.restrict (cap j w)) a (radiusAt n) x) ∂Pstd) ≤
      ENNReal.ofReal (exp (a^2 - a^2/4*j)) * mCircle (cap j w) := by
  let m := mCircle.restrict (cap j w)
  have hm : Measurable (fun p : Ω × B => compensate a w j p.1 * Wt a n p.1 p.2) :=
    ((comp_meas a w j).comp measurable_fst).mul (wt_meas a n)
  calc
    _ = ∫⁻ x, ∫⁻ z, compensate a w j x * Wt a n x z ∂m ∂Pstd := by
      apply lintegral_congr_ae
      filter_upwards [regular_ae] with x hx
      rw [← cutoff_apply a ⟨r_nonneg n,r_lt n⟩ _ (cap_meas j w) hx]
      change compensate a w j x * (mCircle.withDensity (fun z =>
        ENNReal.ofReal (W a (radiusAt n) x z))) (cap j w) = _
      rw [withDensity_apply _ (cap_meas j w),lintegral_const_mul' _ _
        (show compensate a w j x ≠ ∞ from ENNReal.ofReal_ne_top)]
      have he : time (radiusAt n) = n := by rw [time,r_time,Real.log_exp,neg_neg]
      simp only [W,he,Wt,level,m]
    _ ≤ _ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine le_trans (b := ∫⁻ _ : B, ENNReal.ofReal (exp (a^2 - a^2/4*j)) ∂m) ?_
        (by simp [m])
      exact lintegral_mono_ae ((ae_restrict_mem (μ := mCircle) (cap_meas j w)).mono
        fun z hz => coarse_price a hj w z hz)

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem chaos_price (j : ℕ) (w : B) :
    (∫⁻ x, compensate a w j x * (sub_limit ha hb x : Measure B) (cap j w) ∂Pstd) ≤
      ENNReal.ofReal (exp (a^2 - a^2/4*j)) * mCircle (cap j w) := by
  let μ := mCircle.restrict (cap j w)
  have hr (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  have ht := sub_setLimit ha hb (cap j w) radiusAt hr radius_limit
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let F := fun n x => compensate a w j x * ENNReal.ofReal (mass μ a (radiusAt (k n)) x)
  have hm (n) : Measurable (F n) :=
    (comp_meas a w j).mul ((measurable_approx a (radiusAt (k n))).stronglyMeasurable.integral_prod_left'
      (μ := μ)).measurable.ennreal_ofReal
  refine le_trans (b := ∫⁻ x, liminf (fun n => F n x) atTop ∂Pstd) ?_
    ((lintegral_liminf_le hm).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [h,sub_evaluation ha hb _ (cap_meas j w),
      ae_all_iff.mpr fun n => (mass_int μ a (hr n)).coeFn_toL1] with x hx he heq
    have h1 : Tendsto (fun n => mass μ a (radiusAt (k n)) x) atTop
        (𝓝 (sub_setMass ha hb (cap j w) x)) :=
      hx.congr' (Eventually.of_forall fun n => heq (k n))
    rw [← he,Measure.real] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2
    exact (ENNReal.Tendsto.const_mul h2 (Or.inr (show compensate a w j x ≠ ∞ from
      ENNReal.ofReal_ne_top))).liminf_eq.ge
  · refine le_trans (liminf_le_liminf (v := fun _ : ℕ =>
      ENNReal.ofReal (exp (a^2 - a^2/4*j)) * mCircle (cap j w)) ?_) (by rw [liminf_const])
    filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop j)] with n hn
    exact mass_price a hn w

end DiskDet.TripleAction

end
end

/-! ## RadialInsertionBound -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdMarkedBallDecay : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountMarkedBallDecay : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Exponential summability for the mass around any fixed insertion,
including parameters where the unconditioned first moment diverges. -/

open Real
def cost (b : ℝ) (w : B) :=
  ∫⁻ z, ENNReal.ofReal (kernel b 1 (w,z)) ∂mCircle

theorem cost_finite {b : ℝ} (hb : b^2 < 2) (w : B) : cost b w ≠ ∞ := by
  have hm : Measurable (fun z => kernel b 1 (w,z)) :=
    (measurable_kernel b 1).comp (measurable_const.prodMk measurable_id)
  have hi : IntervalIntegrable (angular b) volume (-π) (-π + 2 * π) := by
    rw [show -π + 2 * π = π by ring]
    exact angular_integrable hb
  have h : Integrable (fun z => kernel b 1 (w,z)) mCircle := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    rw [arc, integrable_map_measure hm.aestronglyMeasurable measurable_point.aemeasurable]
    simp only [Function.comp_def, angular_shift]
    have hs := ((angular_periodic b).intervalIntegrable (by positivity) (by finiteness) hi
      (-π - w.val.arg) (π - w.val.arg)).comp_sub_right w.val.arg
    rw [sub_add_cancel,sub_add_cancel,intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [pi_pos])] at hs
    exact hs
  exact h.lintegral_lt_top.ne

theorem cap_price (b : ℝ) (w : B) (j : ℕ) :
    ENNReal.ofReal (exp (b^2/2*j)) * mCircle (cap j w) ≤ cost b w := by
  rw [← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral (cap j w) _)
  have hn : ∀ᵐ z ∂mCircle, z ≠ w := by simp [ae_iff]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (cap_meas j w),ae_restrict_of_ae hn] with z hz hne
  have hl := Real.log_le_log (norm_sub_pos_iff.mpr (mt Subtype.ext hne))
    (show ‖z.val-w.val‖ ≤ exp (-(j:ℝ)) from hz)
  rw [Real.log_exp] at hl
  simp only [kernel,Complex.ofReal_one,one_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg b)]))

def slack (a : ℝ) := (1 - a^2/4)/3

theorem slack_pos {a : ℝ} (ha : 0 < a) (hb : a < 2) : 0 < slack a := by
  unfold slack
  nlinarith

def budgetTerm (a : ℝ) (w : B) (j : ℕ) (x : Ω) (μ : Measure B) :=
  ENNReal.ofReal (exp ((a^2/2 + slack a)*j)) * (compensate a w j x * μ (cap j w))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem budget_mean (w : B) (j : ℕ) :
    (∫⁻ x, budgetTerm a w j x (sub_limit ha hb x : Measure B) ∂Pstd) ≤
      ENNReal.ofReal (exp (-slack a*j + a^2)) * cost (Real.sqrt (2*(1-slack a))) w := by
  let b := Real.sqrt (2*(1-slack a))
  have h : b^2 = 2*(1-slack a) := Real.sq_sqrt (by unfold slack; nlinarith [sq_nonneg a])
  unfold budgetTerm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_left' (chaos_price ha hb j w) _)
    (le_trans ?_ (mul_le_mul_left' (cap_price b w j) _))
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,← Real.exp_add,h]
  exact le_of_eq (by congr 3; unfold slack; ring)

theorem budget_finite (w : B) :
    ∀ᵐ x ∂Pstd, (∑' j, budgetTerm a w j x (sub_limit ha hb x : Measure B)) ≠ ∞ := by
  let b := Real.sqrt (2*(1-slack a))
  have h : b^2 = 2*(1-slack a) := Real.sq_sqrt (by unfold slack; nlinarith [sq_nonneg a])
  have hc : cost b w ≠ ∞ := cost_finite (by rw [h];linarith [slack_pos ha hb]) w
  have hs : Summable (fun n : ℕ => exp (-slack a*n + a^2)) := by
    have hg := summable_geometric_of_lt_one (exp_pos (-slack a)).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos (slack_pos ha hb)))
    simpa only [Real.exp_add,mul_comm (-slack a),Real.exp_nat_mul] using hg.mul_right (exp (a^2))
  have hm (j : ℕ) : Measurable (fun x => budgetTerm a w j x (sub_limit ha hb x : Measure B)) :=
    measurable_const.mul ((comp_meas _ _ _).mul
      ((Measure.measurable_coe (cap_meas j w)).comp (sub_limit_meas ha hb)))
  have ht : (∫⁻ x, ∑' j, budgetTerm a w j x (sub_limit ha hb x : Measure B) ∂Pstd) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun j => budget_mean ha hb w j))
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs.tsum_ofReal_ne_top hc
  exact (ae_lt_top (Measurable.ennreal_tsum hm) ht).mono fun _ hx => hx.ne

end DiskDet.TripleAction

end
end
