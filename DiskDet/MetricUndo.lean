import DiskDet.InteriorBessel

/-! ## InteriorSymbol -/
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

variable {u : Test} {A : H0 →L[ℝ] H0}
variable (ha : ∀ v : Test, A (into v) = into (localMap (smooth u) v))

variable {M t : ℝ}

theorem flat_mode_L2 (i : ℕ) : toL2 (unitMode flat_cont i) = areaMode flat_cont i :=
  (flat_weighted _).symm

include ha in
theorem localized_mode_mass (i : ℕ) :
    ‖toL2 (A (unitMode flat_cont i))‖^2 = coefficientAt flat_cont (ampSq u) i := by
  rw [multiplier_commutes ha,flat_mode_L2,test_mul_norm]
  rfl

include ha in
theorem localized_mode_energy (hb : ∀ z ∈ D, ‖fderiv ℝ u.val z‖ ≤ M) (i : ℕ) :
    2*Real.pi*‖A (unitMode flat_cont i)‖^2 ≤
      minMax flat i * coefficientAt flat_cont (ampSq u) i + 2*M^2 := by
  have h := extended_local_bound ha hb (unitMode flat_cont i)
  rw [flat_weak, multiplier_commutes ha,multiplier_commutes ha,flat_mode_L2,
    test_mul_symmetric,real_inner_self_eq_norm_sq,test_mul_norm,
    (area_orthonormal flat_cont).norm_eq_one i,one_pow,mul_one] at h
  exact h

include ha in
theorem mode_linear_lower (ht : 0 < t) (hb : ∀ z ∈ D, ‖fderiv ℝ u.val z‖ ≤ M) (i : ℕ) :
    Real.exp (-t*minMax flat i) * coefficientAt flat_cont (ampSq u) i -
      Real.exp (-t*minMax flat i) * (t*(2*M^2)) ≤
      linearValue t (minMax flat i) (A (unitMode flat_cont i)) := by
  rw [linearValue,localized_mode_mass ha,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left (localized_mode_energy ha hb i) ht.le]

include ha in
theorem interior_partial (ht : 0 < t) (hb : ∀ z ∈ D, ‖fderiv ℝ u.val z‖ ≤ M)
    (S : Finset ℕ) :
    ∑ i ∈ S, (Real.exp (-t*minMax flat i) * coefficientAt flat_cont (ampSq u) i -
      Real.exp (-t*minMax flat i) * (t*(2*M^2))) ≤ ‖values u‖^2/(4*Real.pi*t) := by
  refine (Finset.sum_le_sum (fun i _ => mode_linear_lower ha ht hb i)).trans ?_
  have h := extended_tested_sum u ht (minMax flat) S
    (area_orthonormal flat_cont) ha (unitMode flat_cont)
  simpa only [flat_mode_L2,defects,sub_self,norm_zero,zero_mul,Finset.sum_const_zero,
    add_zero,one_mul] using h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorBound -/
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

variable {t : ℝ}

theorem interior_upper (u : Test) {M : ℝ} (ht : 0 < t)
    (hb : ∀ z ∈ D, ‖fderiv ℝ u.val z‖ ≤ M) :
    localHeat flat_cont (ampSq u) t - averageArea (ampSq u)/t ≤ M^2/2 := by
  obtain ⟨A,ha⟩ := local_extension (smooth u)
  obtain ⟨K,_,hk⟩ := amplitude_bound u
  have hm : Measurable (ampSq u) := ((smooth u).continuous.pow 2).measurable
  have hc (z : ℂ) : ‖ampSq u z‖ ≤ K^2 := by
    rw [ampSq,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hk z) 2
  obtain ⟨_,_,h'⟩ := geometric_majorant flat_cont
  have h : localHeat flat_cont (ampSq u) t - heat flat t * (t*(2*M^2)) ≤
      ‖values u‖^2/(4*Real.pi*t) :=
    le_of_tendsto ((probe_diagonal flat_cont hm hc ht).sub
      ((h' t ht).1.hasSum.mul_right (t*(2*M^2)))) (Eventually.of_forall (interior_partial ha ht hb))
  have ha' : averageArea (ampSq u) = ‖values u‖^2/(4*Real.pi) := by
    unfold averageArea ampSq
    rw [plain_identity]
  rw [ha',div_div]
  have h₁ := mul_le_mul_of_nonneg_right (flat_heat_upper ht) (by positivity : 0 ≤ t*(2*M^2))
  rw [show 1/(4*t)*(t*(2*M^2)) = M^2/2 by field_simp; ring] at h₁
  linarith

theorem interior_square (u : Test) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      |localHeat flat_cont (ampSq u) t - averageArea (ampSq u)/t| ≤ C := by
  obtain ⟨M,_,hb⟩ := disk_bounds (smooth u)
  refine ⟨max (energyForm u/(4*Real.pi)) (M^2/2), fun t ht => abs_le.mpr ⟨?_,?_⟩⟩
  · refine (neg_le_neg (le_max_left _ _)).trans ?_
    have h := tested_lower u ht
    rw [show averageArea (ampSq u) = ‖values u‖^2/(4*Real.pi) by unfold averageArea ampSq; rw [plain_identity]]
    rw [sub_div, show t * energyForm u / (4 * Real.pi * t) = energyForm u/(4*Real.pi) by field_simp] at h
    rw [div_div]
    linarith
  · exact (interior_upper u ht (fun z hz => (hb z hz).2)).trans (le_max_right _ _)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorPolar -/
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

theorem interior_cutoff (u : Test) :
    ∃ v : Test, ∀ z ∈ tsupport u.val, v.val z = 1 := by
  by_cases h : (tsupport u.val).Nonempty
  · obtain ⟨x,hx,hm⟩ := (compact u).isCompact.exists_isMinOn h slack_smooth.continuous.continuousOn
    have hx' := inside u hx
    rw [D,mem_ball_zero_iff] at hx'
    have hs : 0 < slack x/3 := by unfold slack; nlinarith [norm_nonneg x]
    refine ⟨rimTest hs, fun z hz => (rim_core hs ?_).eq_of_nhds⟩
    rw [core,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg z)]
    have hl : slack x ≤ slack z := hm hz
    unfold slack at *
    linarith
  · exact ⟨u,fun z hz => (h ⟨z,hz⟩).elim⟩

theorem interior_polarization (u : Test) :
    ∃ a b : Test, ∀ z, ampSq a z - ampSq b z = 4*u.val z := by
  obtain ⟨v,h⟩ := interior_cutoff u
  refine ⟨v+u,v-u,fun z => ?_⟩
  change (v.val z + u.val z)^2 - (v.val z - u.val z)^2 = _
  by_cases hz : z ∈ tsupport u.val
  · rw [h z hz]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem interior_polar_integral {μ : Measure ℂ} (u a b : Test)
    (h : ∀ z, ampSq a z - ampSq b z = 4*u.val z) (g : ℂ → ℝ)
    (ha : Integrable (fun z => ampSq a z * g z) μ)
    (hb : Integrable (fun z => ampSq b z * g z) μ) :
    (∫ z, ampSq a z * g z ∂μ) - (∫ z, ampSq b z * g z ∂μ) =
      4*(∫ z, u.val z * g z ∂μ) := by
  rw [← integral_sub ha hb,← integral_const_mul]
  simp only [← sub_mul,h,mul_assoc]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorSigned -/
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

variable (u : Test)

theorem interior_estimate :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → |localHeat flat_cont u.val t - averageArea u.val/t| ≤ C := by
  obtain ⟨a,b,h⟩ := interior_polarization u
  obtain ⟨A,hA⟩ := interior_square a
  obtain ⟨B,hB⟩ := interior_square b
  have hc (w : Test) : Continuous (ampSq w) := (smooth w).continuous.pow 2
  have hi (w : Test) : IntegrableOn (fun z => ampSq w z * 1) D := by
    exact (((hc w).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have hm := interior_polar_integral u a b h (fun _ => 1) (hi a) (hi b)
  simp only [mul_one] at hm
  have he : averageArea (ampSq a) - averageArea (ampSq b) = 4 * averageArea u.val := by
    unfold averageArea
    rw [← sub_div,hm,mul_div_assoc]
  refine ⟨(A+B)/4, fun t ht => ?_⟩
  have hx : localHeat flat_cont (ampSq a) t - localHeat flat_cont (ampSq b) t =
      4 * localHeat flat_cont u.val t := by
    simp only [local_disk]
    exact interior_polar_integral u a b h _ (probe_on_disk (hc a) ht) (probe_on_disk (hc b) ht)
  have hy := congrArg (fun x => x / t) he
  dsimp only at hy
  rw [sub_div,mul_div_assoc] at hy
  rcases abs_le.mp (hA t ht) with ⟨ha,ha'⟩
  rcases abs_le.mp (hB t ht) with ⟨hb,hb'⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem interior_expansion : hasExpansion (localHeat flat_cont u.val) (averageArea u.val) 0 0 0 := by
  obtain ⟨C,h⟩ := interior_estimate u
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [zero_div,add_zero,Real.rpow_zero,Real.norm_eq_abs,abs_one,mul_one] using h t ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorContinuation -/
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

variable (u : Test) {z : ℂ}

theorem interior_analytic (hz : 0 < z.re) : AnalyticAt ℂ (testedMellin u.val) z := by
  have hc := (smooth u).continuous.continuousOn (s := closedBall 0 1)
  obtain ⟨_,_,h⟩ := local_decay flat_cont hc
  have hr : remainderEstimate (averageArea u.val) 0 0 (localHeat flat_cont u.val) 0 := by
    simpa using (interior_expansion u).estimate
  exact remainder_analytic _ _ _ (minMax_pos flat_cont 0)
    (fun _ ht => (local_time_diff flat_cont hc ht).continuousAt.continuousWithinAt)
    h hr (by rwa [neg_zero])

theorem interior_meromorphic :
    MeromorphicOn (testedExtension u.val) {z : ℂ | 0 < z.re} :=
  fun _ hz => regularized_meromorphic _ _ _ (interior_analytic u hz)

theorem interior_regular (hz : 0 < z.re) (hn : z ≠ 1) :
    AnalyticAt ℂ (testedExtension u.val) z := by
  have hp : AnalyticAt ℂ (fun w => (averageArea u.val : ℂ) / (w-1)) z :=
    analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hn)
  have h := ((interior_analytic u hz).fun_add hp).fun_mul (reciprocal_analytic z)
  unfold testedExtension regularized finitePart
  simp only [zero_div,add_zero,zero_mul]
  exact h

theorem interior_variation :
    MeromorphicOn (firstVariation u.val) {z : ℂ | 0 < z.re} := by
  intro z hz
  exact ((MeromorphicAt.const 2 z).fun_mul (.id z)).fun_mul (interior_meromorphic u z hz)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricPackets -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

def scaleTest (u : Test) := localize u (fun z => Real.exp (σ z)) hs.exp

theorem scale_values (u : Test) :
    values (scaleTest hs u) = weighted hs.continuous.continuousOn (into u) := by
  rw [weighted,ContinuousLinearMap.comp_apply,toL2_into]
  apply Lp.ext
  filter_upwards [values_ae (scaleTest hs u), multiply_ae hs.continuous.continuousOn (values u),
    values_ae u] with z hz he hu
  rw [hz,show multiplier hs.continuous.continuousOn (values u) z = _ from he,hu]
  change u.val z * Real.exp (σ z) = densityRoot σ z * u.val z
  by_cases h : z ∈ D
  · rw [densityRoot,if_pos (ball_subset_closedBall h),mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport u.val from fun g => h (inside u g))]

theorem scale_norm (u : Test) : ‖values (scaleTest hs u)‖^2 = mass σ u := by
  rw [scale_values,weighted_mass]

theorem scaled_mass_sum (hσ : ContinuousOn σ (closedBall 0 1)) (u : Test) :
    HasSum (fun i => ⟪areaMode hσ i, values u⟫_ℝ^2) (‖values u‖^2) := by
  have hu : ∀ᵐ z ∂volume, z ∉ D → values u z = 0 := by
    filter_upwards [values_ae u] with z hz h
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport (fun h' => h (inside u h'))
  have h := (area_expansion hσ _ hu).mapL (innerSL ℝ (values u))
  simp only [innerSL_apply,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun i => by rw [sq,real_inner_comm (values u)]

theorem scaled_mode_identity (u : Test) (i : ℕ) :
    minMax σ i * ⟪areaMode hs.continuous.continuousOn i, values (scaleTest hs u)⟫_ℝ^2 =
      2*Real.pi * ⟪into u, modeVec hs.continuous.continuousOn i⟫_ℝ^2 := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  have h := (unit_weak hσ i).2 u
  rw [← show areaMode hσ i = weighted hσ (unitMode hσ i) from rfl,
    ← scale_values hs,unitMode,real_inner_smul_left,real_inner_comm] at h
  have h' := congrArg (fun x : ℝ => x^2) h
  have hr := rate_pos hσ i
  simp only [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi*rate hσ i),
    minMax_eq hσ] at h'
  rw [minMax_eq hσ]
  field_simp at h' ⊢
  nlinarith

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricSums -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

theorem scaled_energy_sum (u : Test) :
    HasSum (fun i => minMax σ i *
      ⟪areaMode hs.continuous.continuousOn i, values (scaleTest hs u)⟫_ℝ^2) (energyForm u) := by
  simp_rw [scaled_mode_identity]
  exact (parseval_mode hs.continuous.continuousOn (into u)).mul_left (2*Real.pi)

theorem scaled_packets_mass (u : Test) (w : ℂ) :
    HasSum (fun i => packetSquare (scaleTest hs u) (areaMode hs.continuous.continuousOn i) w)
      (mass σ u) := by
  rw [← scale_norm hs u,← packet_mass _ w]
  exact (scaled_mass_sum _ (cosine _ w)).add (scaled_mass_sum _ (sine _ w))

theorem scaled_packets_energy (u : Test) (w : ℂ) :
    HasSum (fun i => minMax σ i *
      packetSquare (scaleTest hs u) (areaMode hs.continuous.continuousOn i) w)
      (energyForm u + kinetic w * ‖values u‖^2) := by
  have hc : cosine (scaleTest hs u) w = scaleTest hs (cosine u w) := by
    apply Subtype.ext
    funext z
    exact mul_right_comm _ _ _
  have hd : sine (scaleTest hs u) w = scaleTest hs (sine u w) := by
    apply Subtype.ext
    funext z
    exact mul_right_comm _ _ _
  rw [← packet_energy u w]
  simp only [packetSquare,mul_add,hc,hd]
  exact (scaled_energy_sum hs (cosine u w)).add (scaled_energy_sum hs (sine u w))

variable (hσ : ContinuousOn σ (closedBall 0 1))
def metricTerm (v : Test) (t : ℝ) (i : ℕ) (w : ℂ) :=
  Real.exp (-t*minMax σ i) * packetSquare v (areaMode hσ i) w

theorem metric_nonneg (u : Test) (t : ℝ) (i : ℕ) (w : ℂ) : 0 ≤ metricTerm hσ u t i w :=
  mul_nonneg (Real.exp_pos _).le (packet_nonneg _ _ _)

theorem metric_summable (u : Test) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Summable (fun i => metricTerm hσ u t i w) := by
  have h := (scaled_mass_sum hσ (cosine u w)).add (scaled_mass_sum hσ (sine u w))
  apply Summable.of_nonneg_of_le (fun i => metric_nonneg hσ u t i w) _ h.summable
  intro i
  apply mul_le_of_le_one_left (packet_nonneg _ _ _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (minMax_pos hσ i).le)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricPlancherel -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

theorem weighted_lift (x : H0) :
    ∃ y : H0, toL2 y = weighted hs.continuous.continuousOn x := by
  obtain ⟨A,hA⟩ := local_extension hs.exp
  refine ⟨A x,?_⟩
  refine dense_into.induction_on x (p := fun v => toL2 (A v) = weighted hs.continuous.continuousOn v)
    (isClosed_eq (toL2.continuous.comp A.continuous) (weighted _).continuous) ?_
  intro u
  rw [hA,toL2_into,← scale_values hs]
  rfl

theorem metric_mode (u : Test) (i : ℕ) :
    Integrable (packetSquare u (areaMode hs.continuous.continuousOn i)) ∧
      (∫ w, packetSquare u (areaMode hs.continuous.continuousOn i) w) ≤
        coefficientAt hs.continuous.continuousOn (ampSq u) i := by
  obtain ⟨x,hx⟩ := weighted_lift hs (unitMode hs.continuous.continuousOn i)
  have h := packet_tested u x
  rw [hx,test_mul_norm] at h
  exact h

theorem metric_total (u : Test) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => ∑' i, metricTerm hs.continuous.continuousOn u t i w) ∧
      (∫ w, ∑' i, metricTerm hs.continuous.continuousOn u t i w) ≤ localHeat hs.continuous.continuousOn (ampSq u) t := by
  let a := fun i => Real.exp (-t*minMax σ i) * coefficientAt hs.continuous.continuousOn (ampSq u) i
  have hi (i : ℕ) : Integrable (metricTerm hs.continuous.continuousOn u t i) :=
    (metric_mode hs u i).1.const_mul _
  have he (i : ℕ) : (∫ w, metricTerm hs.continuous.continuousOn u t i w) ≤ a i := by
    unfold metricTerm a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (metric_mode hs u i).2 (Real.exp_pos _).le
  obtain ⟨K,_,hb⟩ := amplitude_bound u
  have hm : Measurable (ampSq u) := ((smooth u).continuous.pow 2).measurable
  have hc (z : ℂ) : ‖ampSq u z‖ ≤ K^2 := by
    rw [ampSq,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
  have h : HasSum a (localHeat hs.continuous.continuousOn (ampSq u) t) := probe_diagonal hs.continuous.continuousOn hm hc ht
  refine positive_fatou (f := fun n w => ∑ i ∈ Finset.range n, metricTerm hs.continuous.continuousOn u t i w)
    (c := fun n => ∑ i ∈ Finset.range n, a i)
    (fun n => integrable_finset_sum _ (fun i _ => hi i))
    (fun n w => Finset.sum_nonneg (fun i _ => metric_nonneg hs.continuous.continuousOn u t i w))
    (fun w => (metric_summable hs.continuous.continuousOn u ht w).hasSum.tendsto_sum_nat) ?_ h.tendsto_sum_nat
  intro n
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => he i


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricTangent -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {t c : ℝ} (u : Test)

theorem metric_rate {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (h : m*‖values u‖^2 ≤ mass σ u ∧ mass σ u ≤ M*‖values u‖^2) :
    ∃ c, 0 < c ∧ c ≤ M ∧ mass σ u = c*‖values u‖^2 := by
  by_cases h₀ : ‖values u‖^2 = 0
  · exact ⟨m,hm,hmM,by rw [h₀] at h ⊢; linarith [h.1,h.2]⟩
  have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h₀)
  exact ⟨mass σ u / ‖values u‖^2, hm.trans_le ((le_div_iff₀ hp).mpr h.1),
    (div_le_iff₀ hp).mpr h.2,(div_mul_cancel₀ _ h₀).symm⟩

theorem metric_tangent (ht : 0 < t) (hc : 0 < c) (hv : mass σ u = c*‖values u‖^2) (w : ℂ) :
    symbol (t/c) w * (mass σ u - t*energyForm u) ≤
      ∑' i, metricTerm hs.continuous.continuousOn (scaleTest hs u) t i w := by
  have h := (((scaled_packets_mass hs u w).mul_left (1+t/c*kinetic w)).sub
    ((scaled_packets_energy hs u w).mul_left t)).mul_left (symbol (t/c) w)
  rw [show (1+t/c*kinetic w)*mass σ u - t*(energyForm u + kinetic w*‖values u‖^2) =
    mass σ u - t*energyForm u by rw [hv]; field_simp; ring] at h
  apply hasSum_le _ h (metric_summable hs.continuous.continuousOn _ ht w).hasSum
  intro i
  have he := Real.add_one_le_exp (t/c*kinetic w - t*minMax σ i)
  have hh := mul_le_mul_of_nonneg_left he (symbol_nonneg (t/c) w)
  unfold symbol at hh
  rw [← Real.exp_add,show -(t/c)*kinetic w + (t/c*kinetic w - t*minMax σ i) =
    -t*minMax σ i by ring] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (packet_nonneg (scaleTest hs u)
    (areaMode hs.continuous.continuousOn i) w))
  unfold symbol
  exact le_of_eq (by ring)

theorem metric_lower (ht : 0 < t) (hc : 0 < c) (hv : mass σ u = c*‖values u‖^2) :
    c * (mass σ u - t*energyForm u) ≤
      4*Real.pi*t * localHeat hs.continuous.continuousOn (ampSq (scaleTest hs u)) t := by
  obtain ⟨hi,he⟩ := metric_total hs (scaleTest hs u) ht
  have hp := div_pos ht hc
  have h := integral_mono ((symbol_integrable hp).mul_const _) hi (metric_tangent hs u ht hc hv)
  rw [integral_mul_const,symbol_integral hp,one_div,inv_mul_eq_div] at h
  apply (div_le_iff₀' (by positivity : 0 < 4*Real.pi*t)).mp
  exact le_trans (le_of_eq (by field_simp)) (h.trans he)

theorem metric_trial {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (h : m*‖values u‖^2 ≤ mass σ u ∧ mass σ u ≤ M*‖values u‖^2) (ht : 0 < t) (k : ℝ) :
    2*k*mass σ u - k^2*‖values u‖^2 - M*t*energyForm u ≤
      4*Real.pi*t * localHeat hs.continuous.continuousOn (ampSq (scaleTest hs u)) t := by
  obtain ⟨b,hb,hbM,he⟩ := metric_rate u hm hmM h
  refine le_trans ?_ (metric_lower hs u ht hb he)
  rw [he]
  have hp : 0 ≤ t*energyForm u := by unfold energyForm; positivity
  linarith [mul_le_mul_of_nonneg_right hbM hp,
    mul_nonneg (sq_nonneg (b-k)) (sq_nonneg ‖values u‖)]

theorem metric_trials :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 < t → ∀ v : Test, ∀ k : ℝ,
      2*k*mass σ v - k^2*‖values v‖^2 - M*t*energyForm v ≤
        4*Real.pi*t * localHeat hs.continuous.continuousOn (ampSq (scaleTest hs v)) t := by
  obtain ⟨m,M,hm,hM,h⟩ := mass_bounds hs.continuous.continuousOn
  refine ⟨M,hM,fun t ht v k => metric_trial hs v (lt_min hm hM) (min_le_right _ _) ?_ ht k⟩
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h v).1,(h v).2⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricWaves -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {p : ℂ → ℝ} (hp : ContDiff ℝ ∞ p)

def unloaded (σ p : ℂ → ℝ) (z : ℂ) := p z * Real.exp (-σ z)

def unloadedMass (σ p : ℂ → ℝ) := ∫ z in D, (unloaded σ p z)^2

include hs hp in
theorem unloaded_smooth : ContDiff ℝ ∞ (unloaded σ p) :=
  hp.mul hs.neg.exp

def waveProbe {f : ℂ → ℝ} (hf : Continuous f) :=
  HarmonicMass.plane (fun z => unloaded σ p z * f z) ((unloaded_smooth hs hp).continuous.mul hf)

theorem probe_transfer (u : Test) {f : ℂ → ℝ} (hf : Continuous f) :
    ⟪values (localMap hp u), HarmonicMass.plane f hf⟫_ℝ =
      ⟪weighted hs.continuous.continuousOn (into u),waveProbe hs hp hf⟫_ℝ := by
  rw [← scale_values hs,← plane_values,← plane_values,waveProbe,
    HarmonicMass.plane_inner,HarmonicMass.plane_inner]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  change u.val z * p z * f z = u.val z * Real.exp (σ z) * (unloaded σ p z * f z)
  rw [unloaded, Real.exp_neg]
  field_simp

theorem probe_mass (w : ℂ) :
    ‖waveProbe hs hp (Complex.continuous_re.comp (wavePhase_cont w))‖^2 +
      ‖waveProbe hs hp (Complex.continuous_im.comp (wavePhase_cont w))‖^2 =
        unloadedMass σ p := by
  have hi {f : ℂ → ℝ} (hf : Continuous f) :
      IntegrableOn (fun z => (unloaded σ p z * f z)^2) D :=
    ((((unloaded_smooth hs hp).continuous.mul hf).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [waveProbe,waveProbe,HarmonicMass.plane_norm_sq,HarmonicMass.plane_norm_sq,
    ← integral_add (hi (Complex.continuous_re.comp (wavePhase_cont w)))
      (hi (Complex.continuous_im.comp (wavePhase_cont w)))]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  simp only [Function.comp_apply,mul_pow,← mul_add,phase_one,mul_one]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricBessel -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {p : ℂ → ℝ} (hp : ContDiff ℝ ∞ p)

include hp in
theorem metric_bessel (u : ℕ → Test) {y : ℕ → Plain} (hy : Orthonormal ℝ y)
    (S : Finset ℕ) (w : ℂ) :
    ∑ i ∈ S, waveDensity (localMap hp (u i)).val w ≤ (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (into (u i))) (y i))*unloadedMass σ p := by
  have h (z : Plain) : ∑ i ∈ S, ⟪weighted hs.continuous.continuousOn (into (u i)),z⟫_ℝ^2 ≤
      (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (into (u i))) (y i))*‖z‖^2 := by
    have he := hy.sum_inner_products_le (s := S) z
    simp only [Real.norm_eq_abs,sq_abs] at he
    refine (Finset.sum_le_sum (fun i _ => wave_defect (weighted hs.continuous.continuousOn (into (u i))) (y i) z)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,add_mul,one_mul]
    exact add_le_add he le_rfl
  simp_rw [packet_coefficient,packetRe,packetIm,probe_transfer hs hp]
  rw [Finset.sum_add_distrib,← probe_mass hs hp w,mul_add]
  exact add_le_add (h _) (h _)


variable {t : ℝ} (ht : 0 < t) (r : ℕ → ℝ) (S : Finset ℕ)
variable {y : ℕ → Plain} (hy : Orthonormal ℝ y)

include ht hy hp in
theorem metric_linear_sum (u : ℕ → Test) :
    ∑ i ∈ S, linearValue t (r i) (into (localMap hp (u i))) ≤
      (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (into (u i))) (y i))*unloadedMass σ p/(4*Real.pi*t) := by
  let C := (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (into (u i))) (y i))*unloadedMass σ p
  have h (w : ℂ) : ∑ i ∈ S, linearWave t (r i) (localMap hp (u i)) w ≤ symbol t w * C := by
    refine (Finset.sum_le_sum (fun i _ => linear_le_symbol t (r i) (localMap hp (u i)) w)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (metric_bessel hs hp u hy S w) (symbol_nonneg t w)
  have he := integral_mono
    (integrable_finset_sum S (fun i _ => linear_integrable t (r i) (localMap hp (u i))))
    ((symbol_integrable ht).mul_const C) h
  rw [integral_finset_sum S (fun i _ => linear_integrable t (r i) (localMap hp (u i))),
    integral_mul_const,symbol_integral ht] at he
  simp_rw [linear_integral] at he
  refine he.trans_eq ?_
  unfold C
  ring


end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricPartition -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

def gradientSq (f : ℂ → ℝ) (z : ℂ) :=
  direction f 1 z ^ 2 + direction f Complex.I z ^ 2

structure MetricPartition (ι : Type) [Fintype ι] (σ : ℂ → ℝ) where
  p : ι → ℂ → ℝ
  k : ι → ℝ
  reg : ∀ i, ContDiff ℝ ∞ (p i)
  pos : ∀ i, 0 < k i
  total : ∀ z ∈ D, ∑ i, (p i z)^2 = 1
  mean : ∀ z ∈ D, ∑ i, k i * (p i z)^2 = Real.exp (2*σ z)

variable (P : MetricPartition ι σ)

def MetricPartition.Cost (L : ℝ) : Prop :=
  ∀ z ∈ D, ∑ i, gradientSq (P.p i) z ≤ L * Real.exp (2*σ z)

def MetricPartition.Spread (δ : ℝ) : Prop :=
  ∀ z ∈ D, ∑ i, (P.k i)^2 * (unloaded σ (P.p i) z)^2 ≤ Real.exp (2*σ z) + δ

theorem partition_twice (u : Test) :
    ∑ i, localMap (P.reg i) (localMap (P.reg i) u) = u := by
  apply Subtype.ext
  funext z
  rw [Submodule.coe_sum,Finset.sum_apply]
  have he (i : ι) : (localMap (P.reg i) (localMap (P.reg i) u)).val z = u.val z * (P.p i z)^2 :=
    (mul_assoc _ _ _).trans (by rw [sq])
  simp_rw [he]
  rw [← Finset.mul_sum]
  by_cases hz : z ∈ D
  · rw [P.total z hz,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport u.val from fun h => hz (inside u h))]

theorem partition_mass (u : Test) :
    ∑ i, P.k i * ‖values (localMap (P.reg i) u)‖^2 = mass σ u := by
  have hi (i : ι) : IntegrableOn (fun z => P.k i * (localMap (P.reg i) u).val z ^ 2) D :=
    ((continuous_const.mul ((smooth (localMap (P.reg i) u)).continuous.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  simp_rw [← plain_identity,← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => hi i)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  dsimp only
  rw [← P.mean z hz,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change P.k i * (u.val z * P.p i z)^2 = _
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricEnergy -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

theorem disk_int {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f D :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
    ball_subset_closedBall

theorem gradient_cont {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) : Continuous (gradientSq q) :=
  ((direction_smooth hq 1).continuous.pow 2).add
    ((direction_smooth hq Complex.I).continuous.pow 2)

theorem gradient_identity {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (u : Test) :
    energyForm (localMap hq u) = 2*Real.pi*⟪into u,into (localMap hq (localMap hq u))⟫_ℝ +
      ∫ z in D, gradientSq q z * (u.val z)^2 := by
  rw [← squareEnergy_integral,← cross_integral,
    ← integral_add (disk_int (cross_cont u (localMap hq (localMap hq u))))
      (disk_int ((gradient_cont hq).mul ((smooth u).continuous.pow 2)))]
  simp only [local_identity,gradientSq]

theorem partition_energy_identity (u : Test) :
    ∑ i, energyForm (localMap (P.reg i) u) = energyForm u +
      ∫ z in D, (∑ i, gradientSq (P.p i) z) * (u.val z)^2 := by
  simp_rw [gradient_identity]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← inner_sum,← map_sum,partition_twice,
    real_inner_self_eq_norm_sq,← integral_finset_sum _ (fun i _ =>
      disk_int ((gradient_cont (P.reg i)).mul ((smooth u).continuous.pow 2)))]
  simp only [Finset.sum_mul,energyForm]

include hs in
theorem partition_energy (hL : P.Cost L) (u : Test) :
    ∑ i, energyForm (localMap (P.reg i) u) ≤ energyForm u + L*mass σ u := by
  rw [partition_energy_identity,mass,← integral_const_mul]
  apply add_le_add le_rfl
  refine setIntegral_mono_on (disk_int ((continuous_finset_sum _ (fun i _ =>
    gradient_cont (P.reg i))).mul ((smooth u).continuous.pow 2)))
    (disk_int (continuous_const.mul ((continuous_const.mul hs.continuous).rexp.mul
      ((smooth u).continuous.pow 2)))) measurableSet_ball ?_
  intro z hz
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hL z hz) (sq_nonneg (u.val z))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricSymbol -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

include hs in
theorem partition_spread (hd : P.Spread δ) :
    ∑ i, (P.k i)^2 * unloadedMass σ (P.p i) ≤ diskArea σ + δ*Real.pi := by
  have hi (i : ι) : IntegrableOn (fun z => (P.k i)^2 * (unloaded σ (P.p i) z)^2) D :=
    disk_int (continuous_const.mul ((unloaded_smooth hs (P.reg i)).continuous.pow 2))
  have hc : (∫ _z in D, δ) = δ*Real.pi := by
    rw [setIntegral_const,Measure.real,D,Complex.volume_ball]
    simp [mul_comm]
  simp_rw [unloadedMass,← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => hi i),← hc,diskArea,
    ← integral_add (disk_int (continuous_const.mul hs.continuous).rexp)
      (disk_int (continuous_const (y := δ)))]
  exact setIntegral_mono_on (integrable_finset_sum _ (fun i _ => hi i))
    (disk_int ((continuous_const.mul hs.continuous).rexp.add continuous_const))
      measurableSet_ball hd

def metricLinear {L : ℝ} (r t : ℝ) (x : H0) :=
  Real.exp (-t*r) * ((1+t*r)*‖weighted hs.continuous.continuousOn x‖^2 -
    t*(2*Real.pi*‖x‖^2 + L*‖weighted hs.continuous.continuousOn x‖^2))

theorem partition_tangent (hL : P.Cost L) (ht : 0 < t) (r : ℝ) (u : Test) :
    metricLinear hs (L := L) r t (into u) ≤
      ∑ i, P.k i * linearValue (t/P.k i) (P.k i*r) (into (localMap (P.reg i) u)) := by
  have he (i : ι) : P.k i * linearValue (t/P.k i) (P.k i*r) (into (localMap (P.reg i) u)) =
      Real.exp (-t*r) * ((1+t*r)*(P.k i*‖values (localMap (P.reg i) u)‖^2) -
        t*energyForm (localMap (P.reg i) u)) := by
    have hk := P.pos i
    rw [linearValue,toL2_into,neg_mul,show t / P.k i * (P.k i * r) = t*r by field_simp,← neg_mul]
    unfold energyForm
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,partition_mass,
      metricLinear,weighted_mass]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (partition_energy hs P hL u) ht.le) _)
    (Real.exp_pos _).le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricFinite -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

variable (hL : P.Cost L) (ht : 0 < t) (r : ℕ → ℝ) (S : Finset ℕ)
variable {y : ℕ → Plain} (hy : Orthonormal ℝ y)

include hL ht hy in
theorem metric_finite (u : ℕ → Test) :
    ∑ i ∈ S, metricLinear hs (L := L) (r i) t (into (u i)) ≤
      (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (into (u i))) (y i)) *
      (∑ j, (P.k j)^2 * unloadedMass σ (P.p j))/(4*Real.pi*t) := by
  refine (Finset.sum_le_sum (fun i _ => partition_tangent hs P hL ht (r i) (u i))).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hk := P.pos j
  rw [← Finset.mul_sum]
  have h := metric_linear_sum hs (P.reg j) (div_pos ht hk) (fun i => P.k j * r i) S hy u
  refine (mul_le_mul_of_nonneg_left h hk.le).trans_eq ?_
  field_simp

include hL ht hy in
theorem metric_extension (x : ℕ → H0) :
    ∑ i ∈ S, metricLinear hs (L := L) (r i) t (x i) ≤
      (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (x i)) (y i)) *
      (∑ j, (P.k j)^2 * unloadedMass σ (P.p j))/(4*Real.pi*t) := by
  have hd : DenseRange (fun u : ℕ → Test => fun i => into (u i)) :=
    DenseRange.piMap (f := fun _ : ℕ => (⇑into)) (fun _ => dense_into)
  refine hd.induction_on (p := fun g => ∑ i ∈ S, metricLinear hs (L := L) (r i) t (g i) ≤
      (1 + ∑ i ∈ S, defects (weighted hs.continuous.continuousOn (g i)) (y i)) *
      (∑ j, (P.k j)^2 * unloadedMass σ (P.p j))/(4*Real.pi*t)) x ?_ ?_
  · apply isClosed_le
    · unfold metricLinear
      fun_prop
    · unfold defects
      fun_prop
  · exact metric_finite hs P hL ht r S hy

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricUpper -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

theorem metric_value (i : ℕ) :
    metricLinear hs (L := L) (minMax σ i) t (unitMode hs.continuous.continuousOn i) =
      Real.exp (-t * minMax σ i) * (1-t*L) := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  rw [metricLinear,unit_energy,show weighted hσ (unitMode hσ i) = areaMode hσ i from rfl,
    (area_orthonormal hσ).norm_eq_one i]
  ring

include hs in
theorem metric_partial (hL : P.Cost L) (hd : P.Spread δ) (ht : 0 < t) (S : Finset ℕ) :
    ∑ i ∈ S, Real.exp (-t*minMax σ i) * (1-t*L) ≤
      (diskArea σ + δ*Real.pi)/(4*Real.pi*t) := by
  let hσ : ContinuousOn σ (closedBall 0 1) := hs.continuous.continuousOn
  have h := metric_extension hs P hL ht (minMax σ) S (area_orthonormal hσ) (unitMode hσ)
  simp only [metric_value,areaMode,defects,sub_self,norm_zero,zero_mul,Finset.sum_const_zero,
    add_zero,one_mul] at h
  exact h.trans (div_le_div_of_nonneg_right (partition_spread hs P hd) (by positivity))

include hs in
theorem metric_upper (hL : P.Cost L) (hd : P.Spread δ) (ht : 0 < t) :
    4*Real.pi*t * (heat σ t * (1-t*L)) ≤ diskArea σ + δ*Real.pi := by
  obtain ⟨_,_,h⟩ := geometric_majorant hs.continuous.continuousOn
  exact (le_div_iff₀' (by positivity : 0 < 4*Real.pi*t)).mp
    (le_of_tendsto ((h t ht).1.hasSum.mul_right (1-t*L))
      (Eventually.of_forall (metric_partial hs P hL hd ht)))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## MetricUndo -/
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

variable {σ : ℂ → ℝ} (hs : ContDiff ℝ ∞ σ)

variable {ι : Type} [Fintype ι]

variable (P : MetricPartition ι σ) {L δ t : ℝ}

theorem scale_cancel (u : Test) : scaleTest hs (scaleTest hs.neg u) = u := by
  apply Subtype.ext
  funext z
  change u.val z * Real.exp (-σ z) * Real.exp (σ z) = _
  rw [mul_assoc,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]

theorem undo_mass (u : Test) : mass σ (scaleTest hs.neg u) = ‖values u‖^2 := by
  rw [← scale_norm hs,scale_cancel]

theorem undo_local (u : Test) (i : ι) :
    scaleTest hs (localMap (P.reg i) (scaleTest hs.neg u)) = localMap (P.reg i) u := by
  have h : localMap (P.reg i) (scaleTest hs.neg u) = scaleTest hs.neg (localMap (P.reg i) u) := by
    apply Subtype.ext
    funext z
    exact mul_right_comm _ _ _
  rw [h,scale_cancel]

theorem undo_partition_mass (u : Test) :
    ∑ i, 2*P.k i*mass σ (localMap (P.reg i) (scaleTest hs.neg u)) = 2*mass σ u := by
  simp_rw [← scale_norm hs,undo_local,mul_assoc (2:ℝ),← Finset.mul_sum,partition_mass,scale_norm]

theorem undo_partition_spread (hd : P.Spread δ) (u : Test) :
    ∑ i, (P.k i)^2 * ‖values (localMap (P.reg i) (scaleTest hs.neg u))‖^2 ≤
      mass σ u + δ*‖values u‖^2 := by
  let v := fun i => localMap (P.reg i) (scaleTest hs.neg u)
  have hi (i : ι) : IntegrableOn (fun z => (P.k i)^2 * (v i).val z^2) D :=
    disk_int (continuous_const.mul ((smooth (v i)).continuous.pow 2))
  have hc := (smooth u).continuous.pow 2
  have hx : Continuous (fun z => Real.exp (2 * σ z)) := (continuous_const.mul hs.continuous).rexp
  simp_rw [← plain_identity,← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => hi i),mass,
    ← integral_add (disk_int (hx.mul hc)) (disk_int (continuous_const.mul hc))]
  refine setIntegral_mono_on (integrable_finset_sum _ (fun i _ => hi i))
    (disk_int ((hx.mul hc).add (continuous_const.mul hc))) measurableSet_ball ?_
  intro z hz
  dsimp only
  rw [← add_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hd z hz) (sq_nonneg (u.val z)))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (P.k i)^2 * (u.val z * Real.exp (-σ z) * P.p i z)^2 = _
  unfold unloaded
  ring

theorem probe_test_int (hσ : ContinuousOn σ (closedBall 0 1)) (ht : 0 < t) (u : Test) :
    Integrable (fun z => ampSq u z * diagonal hσ t z) := by
  obtain ⟨K,_,hb⟩ := amplitude_bound u
  have hm : Measurable (ampSq u) := ((smooth u).continuous.pow 2).measurable
  refine probe_integrable (M := K^2) hm ?_ (diagonal_integrable hσ ht)
  intro z
  rw [ampSq,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2

theorem partition_local (hσ : ContinuousOn σ (closedBall 0 1)) (ht : 0 < t) (u : Test) :
    ∑ i, localHeat hσ (ampSq (localMap (P.reg i) u)) t =
      localHeat hσ (ampSq u) t := by
  unfold localHeat
  rw [← integral_finset_sum _ (fun i _ => probe_test_int hσ ht (localMap (P.reg i) u))]
  apply integral_congr_ae
  filter_upwards [diagonal_supported hσ t] with z hz
  rw [← Finset.sum_mul]
  by_cases h : z ∈ D
  · have he (i : ι) : ampSq (localMap (P.reg i) u) z = ampSq u z * (P.p i z)^2 :=
      mul_pow _ _ _
    simp_rw [he,← Finset.mul_sum,P.total z h,mul_one]
  · simp [hz h]

end DiskDet.Sobolev.DirichletHeat

end
end
