import DiskDet.TestedMultiplier

/-! ## TestedLimit -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

theorem test_mul_values (u v : Test) :
    testProduct u (values v) = values (localize u v.val (smooth v)) := by
  apply Lp.ext
  filter_upwards [test_mul_ae u (values v),values_ae v,
    values_ae (localize u v.val (smooth v))] with z hz hv hw
  rw [hz,hv,hw]
  rfl

theorem test_mul_norm (u : Test) (v : Plain) :
    ‖testProduct u v‖^2 = ∫ z, (u.val z)^2 * (v z)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_mul_ae u v] with z hz
  rw [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow]

theorem packet_tested (u : Test) (x : H0) :
    Integrable (packetSquare u (toL2 x)) ∧
      (∫ w, packetSquare u (toL2 x) w) ≤ ‖testProduct u (toL2 x)‖^2 := by
  obtain ⟨X,hX,h⟩ := mem_closure_iff_seq_limit.mp (dense_into x)
  choose v hv using hX
  have ht : Tendsto (fun n => values (v n)) atTop (𝓝 (toL2 x)) := by
    refine ((toL2.continuous.tendsto x).comp h).congr' (Eventually.of_forall fun n => ?_)
    rw [Function.comp_apply,← hv n,toL2_into]
  refine positive_fatou (f := fun n => packetSquare u (values (v n))) ?_
    (fun n => packet_nonneg u _) ?_ ?_ ((((test_mul_cont u).tendsto _).comp ht).norm.pow 2)
  · intro n
    change Integrable (packetSquare u (values (v n)))
    rw [show packetSquare u (values (v n)) = _ from funext (packet_transform u (v n))]
    exact wave_integrable (compact (localize u (v n).val (smooth (v n)))) (smooth _)
  · intro w
    exact ((ht.inner tendsto_const_nhds).pow 2).add ((ht.inner tendsto_const_nhds).pow 2)
  · intro n
    simp only [Function.comp_apply,packet_transform,wave_mass,test_mul_values,le_refl]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedLower -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

def ampSq (u : Test) (z : ℂ) := (u.val z)^2

theorem packet_weighted (u : Test) (i : ℕ) :
    Integrable (packetSquare u (areaMode flat_cont i)) ∧
      (∫ w, packetSquare u (areaMode flat_cont i) w) ≤ coefficientAt flat_cont (ampSq u) i := by
  have h := packet_tested u (unitMode flat_cont i)
  rw [← flat_weighted,test_mul_norm] at h
  exact h

theorem packet_weighted_total (u : Test) (ht : 0 < t) :
    Integrable (fun w => ∑' i, packetHeat u t i w) ∧
      (∫ w, ∑' i, packetHeat u t i w) ≤ localHeat flat_cont (ampSq u) t := by
  let a := fun i => Real.exp (-t*minMax flat i) * coefficientAt flat_cont (ampSq u) i
  have hi (i : ℕ) : Integrable (packetHeat u t i) :=
    (packet_weighted u i).1.const_mul _
  have he (i : ℕ) : (∫ w, packetHeat u t i w) ≤ a i := by
    unfold packetHeat a
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (packet_weighted u i).2 (Real.exp_pos _).le
  obtain ⟨K,_,hb⟩ := amplitude_bound u
  have hm : Measurable (ampSq u) := ((smooth u).continuous.pow 2).measurable
  have hc (z : ℂ) : ‖ampSq u z‖ ≤ K^2 := by
    rw [ampSq,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
  have h : HasSum a (localHeat flat_cont (ampSq u) t) := probe_diagonal flat_cont hm hc ht
  refine positive_fatou (f := fun n w => ∑ i ∈ Finset.range n, packetHeat u t i w)
    (c := fun n => ∑ i ∈ Finset.range n, a i)
    (fun n => integrable_finset_sum _ (fun i _ => hi i))
    (fun n w => Finset.sum_nonneg (fun i _ => packetHeat_nonneg u t i w))
    (fun w => (packetHeat_sum u ht w).hasSum.tendsto_sum_nat) ?_ h.tendsto_sum_nat
  intro n
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => he i

theorem tested_lower (u : Test) (ht : 0 < t) :
    (‖values u‖^2 - t*energyForm u)/(4*Real.pi*t) ≤ localHeat flat_cont (ampSq u) t := by
  obtain ⟨hi,he⟩ := packet_weighted_total u ht
  have h := integral_mono ((symbol_integrable ht).mul_const _) hi (packetHeat_lower u ht)
  rw [integral_mul_const,symbol_integral ht,one_div,inv_mul_eq_div] at h
  exact h.trans he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedAmplitude -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

def floorAdjust (x : ℝ) := 1 + x * Real.smoothTransition x

theorem floor_positive (x : ℝ) : 0 < floorAdjust x := by
  by_cases h : x ≤ 0
  · simp [floorAdjust,Real.smoothTransition.zero_of_nonpos h]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (le_of_not_ge h) (Real.smoothTransition.nonneg _))

theorem amplitude_exists (hq : ContDiff ℝ ∞ q) :
    ∃ (g : ℂ → ℝ) (B : ℝ), ContDiff ℝ ∞ g ∧ 0 ≤ B ∧ ∀ z ∈ D, g z ^ 2 = B + q z := by
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  have hk : 0 ≤ K := (norm_nonneg _).trans (h 0 (mem_closedBall_self zero_le_one))
  let x := fun z => K+1+q z
  have hc : ContDiff ℝ ∞ x := contDiff_const.add hq
  have hd : ContDiff ℝ ∞ floorAdjust := contDiff_const.add
    (contDiff_id.mul Real.smoothTransition.contDiff)
  refine ⟨fun z => Real.sqrt (floorAdjust (x z)),K+2,
    (hd.comp hc).sqrt (fun z => (floor_positive _).ne'),by positivity,fun z hz => ?_⟩
  have hl : 1 ≤ x z := by
    have he := h z (ball_subset_closedBall hz)
    rw [Real.norm_eq_abs] at he
    unfold x
    linarith [(abs_le.mp he).1]
  rw [Real.sq_sqrt (floor_positive _).le,floorAdjust,
    Real.smoothTransition.one_of_one_le hl,mul_one]
  unfold x
  ring

theorem disk_bounds (hq : ContDiff ℝ ∞ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ D, ‖q z‖ ≤ K ∧ ‖fderiv ℝ q z‖ ≤ K := by
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hq.continuous_fderiv (by simp)).continuousOn
  refine ⟨max K B, (norm_nonneg _).trans ((h 0 (mem_closedBall_self zero_le_one)).trans
    (le_max_left _ _)),fun z hz => ?_⟩
  exact ⟨le_max_of_le_left (h _ (ball_subset_closedBall hz)),
    le_max_of_le_right (hb _ (ball_subset_closedBall hz))⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedProduct -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

theorem product_direction (u : Test) (hu : ∀ z, |u.val z| ≤ 1)
    {z v : ℂ} (hv : ‖v‖ = 1) (hb : ‖q z‖ ≤ M ∧ ‖fderiv ℝ q z‖ ≤ M) :
    direction (localize u q hq).val v z ^ 2 ≤
      2*M^2 + 2*M^2*direction u.val v z ^2 := by
  have ha := (fderiv ℝ q z).le_opNorm v
  rw [hv,mul_one,Real.norm_eq_abs] at ha
  have h₁ := mul_le_mul (hu z) (ha.trans hb.2) (abs_nonneg _) zero_le_one
  rw [one_mul,← abs_mul] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hb.1 2
  rw [sq_abs] at h₂
  rw [Real.norm_eq_abs,sq_abs] at h₃
  unfold direction
  rw [localized_deriv]
  nlinarith [sq_nonneg (u.val z * fderiv ℝ q z v - q z * fderiv ℝ u.val z v),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (fderiv ℝ u.val z v))]

theorem product_point (u : Test) (hu : ∀ z, |u.val z| ≤ 1)
    {z : ℂ} (hb : ‖q z‖ ≤ M ∧ ‖fderiv ℝ q z‖ ≤ M) :
    squareEnergy (localize u q hq) z ≤ 4*M^2 + 2*M^2*squareEnergy u z := by
  unfold squareEnergy
  linarith [product_direction hq u hu norm_one hb,product_direction hq u hu Complex.norm_I hb]

theorem product_energy (u : Test) (hu : ∀ z, |u.val z| ≤ 1)
    (hb : ∀ z ∈ D, ‖q z‖ ≤ M ∧ ‖fderiv ℝ q z‖ ≤ M) :
    energyForm (localize u q hq) ≤ 4*M^2*Real.pi + 2*M^2*energyForm u := by
  have hi : IntegrableOn (fun _ : ℂ => 4*M^2) D :=
    integrableOn_const measure_ball_lt_top.ne
  have h := setIntegral_mono_on (squareEnergy_integrable (localize u q hq))
    (hi.add ((squareEnergy_integrable u).const_mul (2*M^2))) measurableSet_ball
    (fun z hz => product_point hq u hu (hb z hz))
  have he : volume.real D = Real.pi := by simp [Measure.real,D]
  simp only [Pi.add_apply] at h
  rw [squareEnergy_integral,integral_add hi ((squareEnergy_integrable u).const_mul (2*M^2)),
    setIntegral_const,smul_eq_mul,he,mul_comm Real.pi,integral_const_mul,squareEnergy_integral] at h
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedCost -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

theorem product_mass (hs : 0 < s) (h : s ≤ 1/2) (hb : ∀ z ∈ D, ‖q z‖ ≤ M) :
    (∫ z in D, q z ^ 2) - 2*s*Real.pi*M^2 ≤
      ‖values (localize (rimTest hs) q hq)‖^2 := by
  let v := localize (rimTest hs) q hq
  have hi (f : ℂ → ℝ) (hf : Continuous f) : IntegrableOn (fun z => f z ^ 2) D :=
    ((hf.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have hm : volume (D \ core s) < ⊤ := lt_of_le_of_lt (measure_mono diff_subset)
    measure_ball_lt_top
  have he := norm_setIntegral_le_of_norm_le_const (f := fun z => q z ^ 2) (C := M^2)
    hm (fun z hz => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz.1) 2)
  rw [integral_diff (show MeasurableSet (core s) from measurableSet_ball)
    (hi q hq.continuous) (core_subset hs),rim_area hs h,Real.norm_eq_abs,mul_comm (M^2)] at he
  have hh : (∫ z in core s, (v.val z)^2) = ∫ z in core s, q z ^ 2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    change ((rimTest hs).val z * q z)^2 = _
    rw [(rim_core hs hz).eq_of_nhds,one_mul]
  rw [← plain_identity]
  refine le_trans ?_ (setIntegral_mono_set (hi v.val (smooth v).continuous)
    (ae_of_all _ fun _ => sq_nonneg _) (core_subset hs).eventuallyLE)
  rw [hh]
  linarith [(abs_le.mp he).2]

theorem product_cost :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (hs : 0 < s), s ≤ 1/2 →
      (∫ z in D, q z ^ 2) - K*s ≤ ‖values (localize (rimTest hs) q hq)‖^2 -
        s^2 * energyForm (localize (rimTest hs) q hq) := by
  obtain ⟨M,_,hb⟩ := disk_bounds hq
  obtain ⟨C,hc,he⟩ := rim_energy
  refine ⟨6*Real.pi*M^2+2*M^2*C,by positivity,fun s hs h => ?_⟩
  have hm := product_mass hq hs h (fun z hz => (hb z hz).1)
  have hl := product_energy hq (rimTest hs) (rim_bound hs) hb
  have hh := (le_div_iff₀ hs).mp (he s hs h)
  have hv := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*M^2*s by positivity)
  have hw := mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith)
    (show 0 ≤ 4*M^2*Real.pi by positivity)
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg s)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedComparison -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

theorem local_disk (q : ℂ → ℝ) (t : ℝ) :
    localHeat flat_cont q t = ∫ z in D, q z * diagonal flat_cont t z := by
  rw [localHeat,← integral_indicator (show MeasurableSet D from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [diagonal_supported flat_cont t] with z hz
  by_cases h : z ∈ D
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hz h,mul_zero]

theorem probe_on_disk (hc : Continuous q) (ht : 0 < t) :
    IntegrableOn (fun z => q z * diagonal flat_cont t z) D := by
  obtain ⟨M,_,hb⟩ := probe_bounded hc.continuousOn
  apply (probe_integrable (probe_meas hc.continuousOn) hb
    (diagonal_integrable flat_cont ht)).integrableOn.congr_fun _ measurableSet_ball
  intro z hz
  dsimp only
  rw [diskProbe,indicator_of_mem (ball_subset_closedBall hz)]

theorem tested_compare (hs : 0 < s) (ht : 0 < t) :
    localHeat flat_cont (ampSq (localize (rimTest hs) q hq)) t ≤
      localHeat flat_cont (fun z => q z ^ 2) t := by
  rw [local_disk,local_disk]
  apply setIntegral_mono_on
    (probe_on_disk ((smooth (localize (rimTest hs) q hq)).continuous.pow 2) ht)
    (probe_on_disk (hq.continuous.pow 2) ht) measurableSet_ball
  intro z _
  apply mul_le_mul_of_nonneg_right _ (diagonal_nonneg _ _ _)
  change ((rimTest hs).val z * q z)^2 ≤ _
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (rim_bound hs z)

theorem local_add_const (hc : Continuous q) (B : ℝ) (ht : 0 < t) :
    localHeat flat_cont (fun z => B + q z) t =
    B * heat flat t + localHeat flat_cont q t := by
  rw [local_disk,local_disk]
  simp_rw [add_mul]
  rw [integral_add ((diagonal_integrable flat_cont ht).integrableOn.const_mul B)
    (probe_on_disk hc ht),integral_const_mul,diagonal_disk flat_cont ht]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedSigned -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

include hq in
theorem square_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      (∫ z in D, q z ^ 2) - 4*Real.pi*t * localHeat flat_cont (fun z => q z ^ 2) t ≤
        K*Real.sqrt t := by
  obtain ⟨K,hK,h⟩ := product_cost hq
  refine ⟨K,hK,fun t ht ht' => ?_⟩
  have hs := Real.sqrt_pos_of_pos ht
  have hl := h _ hs (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  rw [Real.sq_sqrt ht.le] at hl
  have he := (tested_lower _ ht).trans (tested_compare hq hs ht)
  linarith [(div_le_iff₀ (by positivity : 0 < 4*Real.pi*t)).mp he]

def testedError (q : ℂ → ℝ) (t : ℝ) :=
  (∫ z in D, q z) - 4*Real.pi*t * localHeat flat_cont q t

include hq in
theorem signed_lower :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      testedError q t ≤ K*Real.sqrt t := by
  obtain ⟨g,B,hg,hb,he⟩ := amplitude_exists hq
  obtain ⟨K,hK,h⟩ := square_lower hg
  refine ⟨K,hK,fun t ht ht' => ?_⟩
  have h₁ : localHeat flat_cont (fun z => g z ^ 2) t =
      B * heat flat t + localHeat flat_cont q t := by
    rw [← local_add_const hq.continuous B ht,local_disk,local_disk]
    exact setIntegral_congr_fun measurableSet_ball fun z hz => by rw [he z hz]
  have hi : IntegrableOn q D :=
    (hq.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have hv : volume.real D = Real.pi := by simp [Measure.real,D]
  have hb' : IntegrableOn (fun _ : ℂ => B) D := integrableOn_const measure_ball_lt_top.ne
  have hh := h t ht ht'
  rw [h₁,setIntegral_congr_fun (show MeasurableSet D from measurableSet_ball) he,
    integral_add hb' hi,setIntegral_const,
    hv,smul_eq_mul] at hh
  have hu := (le_div_iff₀ (by positivity)).mp (flat_heat_upper ht)
  unfold testedError
  linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg Real.pi_pos.le hb)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedLeading -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

theorem tested_neg (q : ℂ → ℝ) (t : ℝ) : testedError (-q) t = -testedError q t := by
  simp only [testedError,localHeat,Pi.neg_apply,neg_mul,integral_neg,mul_neg]
  ring

include hq in
theorem tested_estimate :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
      |testedError q t| ≤ K*Real.sqrt t := by
  obtain ⟨A,hA,h⟩ := signed_lower hq
  obtain ⟨B,_,h'⟩ := signed_lower (q := -q) hq.neg
  refine ⟨max A B,hA.trans (le_max_left _ _),fun t ht ht' => abs_le.mpr ⟨?_,?_⟩⟩
  · have he := h' t ht ht'
    rw [tested_neg] at he
    exact neg_le.mp (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  · exact (h t ht ht').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

def averageArea (q : ℂ → ℝ) := (∫ z in D, q z)/(4*Real.pi)

include hq in
theorem tested_remainder :
    (fun t : ℝ => localHeat flat_cont q t - averageArea q / t) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-(1/2:ℝ))) := by
  obtain ⟨K,_,hk⟩ := tested_estimate hq
  apply Asymptotics.IsBigO.of_bound (K/(4*Real.pi))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht h'
  have hp : 0 < t := ht
  have hd := hk t hp h'.le
  rw [Real.norm_eq_abs,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (Real.sqrt t)⁻¹)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*Real.pi*t by positivity)
  rw [← abs_of_pos (by positivity : 0 < 4*Real.pi*t),← abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi*t),
    show 4*Real.pi*t * (localHeat flat_cont q t - averageArea q / t) = -testedError q t by
      unfold testedError averageArea
      field_simp
      ring,abs_neg]
  refine hd.trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedMellin -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

variable {z : ℂ}

include hq in
theorem tested_subtraction :
    remainderEstimate (averageArea q) 0 0 (localHeat flat_cont q) (-(1/2)) := by
  have h : hasExpansion (localHeat flat_cont q) (averageArea q) 0 0 (-(1/2)) := by
    simpa only [hasExpansion,zero_div,add_zero] using tested_remainder hq
  simpa using h.estimate


include hq in
theorem tested_convergent (hz : 1 < z.re) :
    MellinConvergent (liftTime (localHeat flat_cont q)) z := by
  have hc : ContinuousOn q (closedBall 0 1) := hq.continuous.continuousOn
  obtain ⟨_,_,h⟩ := local_decay flat_cont hc
  have ht : ContinuousOn (localHeat flat_cont q) (Ioi 0) :=
    fun _ hp => (local_time_diff flat_cont hc hp).continuousAt.continuousWithinAt
  have he := mellinConvergent_of_isBigO_rpow_exp (b := 1/2) (s := z) (minMax_pos flat_cont 0)
    (subtracted_local (averageArea q) 0 0 ht) (subtracted_large _ _ _ h)
    (tested_subtraction hq) (by linarith)
  have hh := (hasMellin_add he (singular_mellin (averageArea q) 0 0 hz).1).1
  simpa only [subtracted,sub_add_cancel] using hh

include hq in
theorem tested_mellin (hz : 1 < z.re) :
    HasMellin (liftTime (localHeat flat_cont q)) z
      (localZeta flat_cont q z * Complex.Gamma z) := by
  have hc : ContinuousOn q (closedBall 0 1) := hq.continuous.continuousOn
  obtain ⟨K,_,hb⟩ := probe_bounded hc
  have he := local_mellin flat_cont hz (probe_meas hc) hb
  rw [local_probe flat_cont q,local_zeta_probe flat_cont q] at he
  exact ⟨tested_convergent hq hz,he⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedExtension -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

variable {z : ℂ}
def testedMellin (q : ℂ → ℝ) :=
  _root_.mellin (subtracted (averageArea q) 0 0 (localHeat flat_cont q))

def testedExtension (q : ℂ → ℝ) :=
  regularized (averageArea q) 0 0 (localHeat flat_cont q)

include hq in
theorem tested_analytic (hz : 1/2 < z.re) : AnalyticAt ℂ (testedMellin q) z := by
  have hc := hq.continuous.continuousOn (s := closedBall 0 1)
  obtain ⟨_,_,h⟩ := local_decay flat_cont hc
  exact remainder_analytic _ _ _ (minMax_pos flat_cont 0)
    (fun _ ht => (local_time_diff flat_cont hc ht).continuousAt.continuousWithinAt)
    h (tested_subtraction hq) (by rwa [neg_neg])

include hq in
theorem tested_agrees (hz : 1 < z.re) :
    testedExtension q z = localZeta flat_cont q z :=
  regularized_agrees _ _ _ hz (tested_mellin hq hz)

include hq in
theorem tested_meromorphic :
    MeromorphicOn (testedExtension q) {z : ℂ | 1/2 < z.re} :=
  fun _ hz => regularized_meromorphic _ _ _ (tested_analytic hq hz)

include hq in
theorem tested_regular (hz : 1/2 < z.re) (hn : z ≠ 1) :
    AnalyticAt ℂ (testedExtension q) z := by
  refine regularized_analytic _ _ _ (tested_analytic hq hz) hn ?_
  intro he
  rw [he] at hz
  norm_num at hz

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedResidue -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

def testedCancelled (q : ℂ → ℝ) (z : ℂ) :=
  ((z-1)*testedMellin q z + averageArea q) * (Complex.Gamma z)⁻¹

include hq in
theorem testedCancelled_analytic {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ (testedCancelled q) z :=
  (((analyticAt_id.fun_sub analyticAt_const).fun_mul
    (tested_analytic hq hz)).fun_add analyticAt_const).fun_mul (reciprocal_analytic z)

theorem testedCancelled_agrees {z : ℂ} (hn : z ≠ 1) :
    (z-1)*testedExtension q z = testedCancelled q z := by
  have h : z-1 ≠ 0 := sub_ne_zero.mpr hn
  simp only [testedExtension,regularized,finitePart,zero_div,add_zero,zero_mul,
    testedCancelled,testedMellin]
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ h]

include hq in
theorem tested_residue : Tendsto (fun z : ℂ => (z-1)*testedExtension q z)
    (𝓝[≠] 1) (𝓝 (averageArea q : ℂ)) := by
  have h := (testedCancelled_analytic hq (by norm_num : 1/2 < (1:ℂ).re)).continuousAt
  have he : testedCancelled q 1 = averageArea q := by
    simp [testedCancelled,Complex.Gamma_one]
  rw [← he]
  apply h.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (testedCancelled_agrees hz).symm

def firstVariation (q : ℂ → ℝ) (z : ℂ) := 2*z*testedExtension q z

include hq in
theorem variation_agrees {z : ℂ} (hz : 1 < z.re) :
    HasDerivAt (fun r => zeta (line flat q r) z) (firstVariation q z) 0 := by
  rw [firstVariation,tested_agrees hq hz]
  exact zeta_first_variation flat_cont hq.continuous.continuousOn hz

include hq in
theorem variation_meromorphic :
    MeromorphicOn (firstVariation q) {z : ℂ | 1/2 < z.re} := by
  intro z hz
  exact ((MeromorphicAt.const 2 z).fun_mul (.id z)).fun_mul (tested_meromorphic hq z hz)

include hq in
theorem variation_residue :
    Tendsto (fun z : ℂ => (z-1)*firstVariation q z)
      (𝓝[≠] 1) (𝓝 (2*(averageArea q : ℂ))) := by
  have hi : Tendsto (fun z : ℂ => z) (𝓝[≠] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he := (hi.const_mul (2:ℂ)).mul (tested_residue hq)
  rw [mul_one] at he
  refine he.congr' (Eventually.of_forall fun z => ?_)
  unfold firstVariation
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorProduct -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

def localMap (hq : ContDiff ℝ ∞ q) : Test →ₗ[ℝ] Test where
  toFun u := localize u q hq
  map_add' u v := by
    apply Subtype.ext
    funext z
    change (u.val z + v.val z)*q z = u.val z*q z + v.val z*q z
    ring
  map_smul' c u := by
    apply Subtype.ext
    funext z
    change c*u.val z*q z = c*(u.val z*q z)
    ring

theorem local_deriv_bound (u : Test) {z v : ℂ} (hv : ‖v‖ = 1)
    (hb : ‖q z‖ ≤ M ∧ ‖fderiv ℝ q z‖ ≤ M) :
    direction (localMap hq u).val v z ^ 2 ≤
      2*M^2*(u.val z)^2 + 2*M^2*direction u.val v z ^ 2 := by
  have ha := (fderiv ℝ q z).le_opNorm v
  rw [hv,mul_one,Real.norm_eq_abs] at ha
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (ha.trans hb.2) 2
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) hb.1 2
  rw [sq_abs] at h₂
  rw [Real.norm_eq_abs,sq_abs] at h₃
  change (fderiv ℝ (localize u q hq).val z v)^2 ≤ _
  rw [localized_deriv]
  unfold direction
  nlinarith [sq_nonneg (u.val z * fderiv ℝ q z v - q z * fderiv ℝ u.val z v),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (fderiv ℝ u.val z v)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (u.val z))]

theorem local_energy_bound (u : Test) (hb : ∀ z ∈ D, ‖q z‖ ≤ M ∧ ‖fderiv ℝ q z‖ ≤ M) :
    energyForm (localMap hq u) ≤ 4*M^2*‖values u‖^2 + 2*M^2*energyForm u := by
  have hi : IntegrableOn (fun z => (u.val z)^2) D :=
    (((smooth u).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [← squareEnergy_integral,← plain_identity,← squareEnergy_integral,
    ← integral_const_mul,← integral_const_mul,← integral_add
      (hi.const_mul _) ((squareEnergy_integrable u).const_mul _)]
  apply setIntegral_mono_on (squareEnergy_integrable _)
    ((hi.const_mul _).add ((squareEnergy_integrable u).const_mul _)) measurableSet_ball
  intro z hz
  simp only [Pi.add_apply,squareEnergy]
  linarith [local_deriv_bound hq u norm_one (hb z hz),
    local_deriv_bound hq u Complex.norm_I (hb z hz)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorExtension -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

theorem local_norm_bound :
    ∃ C : ℝ, ∀ u : Test, ‖into (localMap hq u)‖ ≤ C*‖into u‖ := by
  obtain ⟨B,_,hb⟩ := disk_bounds hq
  let K := 4*B^2*‖toL2‖^2 + 2*B^2*(2*Real.pi)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨Real.sqrt (K/(2*Real.pi)),fun u => ?_⟩
  have h := local_energy_bound hq u hb
  have hl := pow_le_pow_left₀ (norm_nonneg _) (toL2.le_opNorm (into u)) 2
  rw [toL2_into,mul_pow] at hl
  rw [← Real.sqrt_sq (norm_nonneg (into u)),← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold K
  unfold energyForm at h
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*B^2)]

theorem local_extension :
    ∃ A : H0 →L[ℝ] H0, ∀ u : Test, A (into u) = into (localMap hq u) := by
  obtain ⟨C,h⟩ := local_norm_bound hq
  obtain ⟨r,hr⟩ := into.rangeRestrict.exists_rightInverse_of_surjective into.range_rangeRestrict
  let R := LinearMap.range into
  have he (x : R) : into (r x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hr x)
  have hd : DenseRange R.subtypeL := by
    apply dense_into.mono
    rintro _ ⟨u,rfl⟩
    exact ⟨into.rangeRestrict u,rfl⟩
  have hi := R.subtypeₗᵢ.isometry.isUniformInducing
  let F := (into.comp ((localMap hq).comp r)).mkContinuous C (by
    intro x
    exact (h (r x)).trans (by rw [he]; exact le_rfl))
  refine ⟨F.extend R.subtypeL hd hi, fun u => ?_⟩
  change F.extend R.subtypeL hd hi (R.subtypeL (into.rangeRestrict u)) = _
  rw [ContinuousLinearMap.extend_eq]
  change into (localMap hq (r (into.rangeRestrict u))) = _
  rw [show r (into.rangeRestrict u) = u from into_injective (he _)]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorForm -/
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

variable {q : ℂ → ℝ} {M t : ℝ}

variable {s : ℝ} (hq : ContDiff ℝ ∞ q)

def crossEnergy (u v : Test) (z : ℂ) :=
  direction u.val 1 z * direction v.val 1 z +
  direction u.val Complex.I z * direction v.val Complex.I z

theorem cross_cont (u v : Test) : Continuous (crossEnergy u v) :=
  (((direction_smooth (smooth u) 1).continuous).mul
    (direction_smooth (smooth v) 1).continuous).add
    ((direction_smooth (smooth u) Complex.I).continuous.mul
      (direction_smooth (smooth v) Complex.I).continuous)

theorem cross_integral (u v : Test) :
    (∫ z in D, crossEnergy u v z) = 2*Real.pi*⟪into u,into v⟫_ℝ := by
  rw [energy,mul_inv_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]
  rfl

theorem local_direction (u : Test) (v z : ℂ) :
    direction (localMap hq u).val v z =
      u.val z * direction q v z + q z * direction u.val v z :=
  localized_deriv u q hq z v

theorem local_identity (u : Test) (z : ℂ) :
    squareEnergy (localMap hq u) z =
      crossEnergy u (localMap hq (localMap hq u)) z +
        (direction q 1 z ^ 2 + direction q Complex.I z ^ 2)*(u.val z)^2 := by
  simp only [squareEnergy,crossEnergy,local_direction]
  rw [show (localMap hq u).val z = u.val z*q z from rfl]
  ring

theorem local_energy_compare (u : Test)
    (hb : ∀ z ∈ D, ‖fderiv ℝ q z‖ ≤ M) :
    energyForm (localMap hq u) ≤ 2*Real.pi*⟪into u,into (localMap hq (localMap hq u))⟫_ℝ +
      2*M^2*‖values u‖^2 := by
  let v := localMap hq (localMap hq u)
  have hc : IntegrableOn (crossEnergy u v) D :=
    ((cross_cont u v).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun z => (u.val z)^2) D :=
    (((smooth u).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [← squareEnergy_integral,← cross_integral,← plain_identity,← integral_const_mul,
    ← integral_add hc (hi.const_mul _)]
  apply setIntegral_mono_on (squareEnergy_integrable _) (hc.add (hi.const_mul _)) measurableSet_ball
  intro z hz
  have he (w : ℂ) (hw : ‖w‖ = 1) : direction q w z ^ 2 ≤ M^2 := by
    have h := (fderiv ℝ q z).le_opNorm w
    rw [hw,mul_one,Real.norm_eq_abs] at h
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (hb z hz)) 2
  simp only [Pi.add_apply,local_identity,v]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith [he 1 norm_one,he Complex.I Complex.norm_I]) (sq_nonneg _))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorLimit -/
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

include ha in
theorem multiplier_commutes (x : H0) :
    toL2 (A x) = testProduct u (toL2 x) := by
  have h : (fun y => toL2 (A y)) = (fun y => testProduct u (toL2 y)) := by
    apply dense_into.equalizer (toL2.continuous.comp A.continuous)
      ((test_mul_cont u).comp toL2.continuous)
    funext v
    change toL2 (A (into v)) = testProduct u (toL2 (into v))
    rw [ha,toL2_into,toL2_into,test_mul_values]
    have he : localMap (smooth u) v = localize u v.val (smooth v) := by
      apply Subtype.ext
      exact mul_comm v.val u.val
    rw [he]
  exact congrFun h x

include ha in
theorem extended_local_bound {M : ℝ} (hb : ∀ z ∈ D, ‖fderiv ℝ u.val z‖ ≤ M) (x : H0) :
    2*Real.pi*‖A x‖^2 ≤ 2*Real.pi*⟪x,A (A x)⟫_ℝ + 2*M^2*‖toL2 x‖^2 := by
  refine dense_into.induction_on (p := fun y => 2*Real.pi*‖A y‖^2 ≤
    2*Real.pi*⟪y,A (A y)⟫_ℝ + 2*M^2*‖toL2 y‖^2) x ?_ ?_
  · apply isClosed_le <;> fun_prop
  intro v
  rw [ha,ha,toL2_into]
  exact local_energy_compare (smooth u) v hb

theorem test_mul_symmetric (u : Test) (x y : Plain) :
    ⟪x,testProduct u y⟫_ℝ = ⟪testProduct u x,y⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_mul_ae u x,test_mul_ae u y] with z hx hy
  simp only [hx,hy,RCLike.inner_apply']
  simp
  ring

theorem flat_weak (i : ℕ) (x : H0) :
    2*Real.pi*⟪unitMode flat_cont i,x⟫_ℝ =
      minMax flat i * ⟪areaMode flat_cont i,toL2 x⟫_ℝ := by
  refine dense_into.induction_on (p := fun y => 2*Real.pi*⟪unitMode flat_cont i,y⟫_ℝ =
    minMax flat i * ⟪areaMode flat_cont i,toL2 y⟫_ℝ) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [areaMode,← flat_weighted (into v)]
  exact (unit_weak flat_cont i).2 v

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## InteriorBessel -/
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

variable (p : Test)

theorem localized_bessel (u : ℕ → Test) {y : ℕ → Plain} (hy : Orthonormal ℝ y)
    (S : Finset ℕ) (w : ℂ) :
    ∑ i ∈ S, waveDensity (localMap (smooth p) (u i)).val w ≤ (1 + ∑ i ∈ S, defects (values (u i)) (y i))*‖values p‖^2 := by
  have h (z : Plain) : ∑ i ∈ S, ⟪values (u i),z⟫_ℝ^2 ≤
      (1 + ∑ i ∈ S, defects (values (u i)) (y i))*‖z‖^2 := by
    have he := hy.sum_inner_products_le (s := S) z
    simp only [Real.norm_eq_abs,sq_abs] at he
    refine (Finset.sum_le_sum (fun i _ => wave_defect (values (u i)) (y i) z)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.sum_mul,add_mul,one_mul]
    exact add_le_add he le_rfl
  have hh (i : ℕ) : waveDensity (localMap (smooth p) (u i)).val w =
      packetSquare p (values (u i)) w := by
    rw [packet_transform]
    have he : localMap (smooth p) (u i) = localize p (u i).val (smooth (u i)) :=
      Subtype.ext (mul_comm _ _)
    rw [he]
  simp_rw [hh,packetSquare]
  rw [Finset.sum_add_distrib,← packet_mass p w,mul_add]
  exact add_le_add (h _) (h _)


variable {t : ℝ} (ht : 0 < t) (r : ℕ → ℝ) (S : Finset ℕ)
variable {y : ℕ → Plain} (hy : Orthonormal ℝ y)

include ht hy in
theorem linear_tested_sum (u : ℕ → Test) :
    ∑ i ∈ S, linearValue t (r i) (into (localMap (smooth p) (u i))) ≤
      (1 + ∑ i ∈ S, defects (values (u i)) (y i))*‖values p‖^2/(4*Real.pi*t) := by
  let C := (1 + ∑ i ∈ S, defects (values (u i)) (y i))*‖values p‖^2
  have h (w : ℂ) : ∑ i ∈ S, linearWave t (r i) (localMap (smooth p) (u i)) w ≤ symbol t w * C := by
    refine (Finset.sum_le_sum (fun i _ => linear_le_symbol t (r i) (localMap (smooth p) (u i)) w)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (localized_bessel p u hy S w) (symbol_nonneg t w)
  have he := integral_mono
    (integrable_finset_sum S (fun i _ => linear_integrable t (r i) (localMap (smooth p) (u i))))
    ((symbol_integrable ht).mul_const C) h
  rw [integral_finset_sum S (fun i _ => linear_integrable t (r i) (localMap (smooth p) (u i))),
    integral_mul_const,symbol_integral ht] at he
  simp_rw [linear_integral] at he
  refine he.trans_eq ?_
  unfold C
  ring

variable {A : H0 →L[ℝ] H0}
variable (ha : ∀ v : Test, A (into v) = into (localMap (smooth p) v))

include ht hy ha in
theorem extended_tested_sum (x : ℕ → H0) :
    ∑ i ∈ S, linearValue t (r i) (A (x i)) ≤
      (1 + ∑ i ∈ S, defects (toL2 (x i)) (y i))*‖values p‖^2/(4*Real.pi*t) := by
  have hd : DenseRange (fun u : ℕ → Test => fun i => into (u i)) :=
    DenseRange.piMap (f := fun _ : ℕ => (⇑into)) (fun _ => dense_into)
  refine hd.induction_on (p := fun g => ∑ i ∈ S, linearValue t (r i) (A (g i)) ≤
    (1 + ∑ i ∈ S, defects (toL2 (g i)) (y i))*‖values p‖^2/(4*Real.pi*t)) x ?_ ?_
  · apply isClosed_le
    · unfold linearValue
      fun_prop
    · unfold defects
      fun_prop
  · intro u
    simp only [toL2_into,ha]
    exact linear_tested_sum p ht r S hy u

end DiskDet.Sobolev.DirichletHeat

end
end
