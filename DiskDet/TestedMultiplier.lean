import DiskDet.WaveBessel

/-! ## WaveEnvelope -/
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

variable {t : ℝ} (ht : 0 < t) (r : ℕ → ℝ) (S : Finset ℕ)
variable {y : ℕ → Plain} (hy : Orthonormal ℝ y)

include ht hy in
theorem linear_sum_bound (u : ℕ → Test) :
    ∑ i ∈ S, linearValue t (r i) (into (u i)) ≤
      (1 + ∑ i ∈ S, defects (values (u i)) (y i))/(4*t) := by
  let C := (1 + ∑ i ∈ S, defects (values (u i)) (y i))*Real.pi
  have h (w : ℂ) : ∑ i ∈ S, linearWave t (r i) (u i) w ≤ symbol t w * C := by
    refine (Finset.sum_le_sum (fun i _ => linear_le_symbol t (r i) (u i) w)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (wave_bessel u hy S w) (symbol_nonneg t w)
  have he := integral_mono
    (integrable_finset_sum S (fun i _ => linear_integrable t (r i) (u i)))
    ((symbol_integrable ht).mul_const C) h
  rw [integral_finset_sum S (fun i _ => linear_integrable t (r i) (u i)),
    integral_mul_const,symbol_integral ht] at he
  simp_rw [linear_integral] at he
  refine he.trans_eq ?_
  unfold C
  field_simp

include ht hy in
theorem extension_sum_bound (x : ℕ → H0) :
    ∑ i ∈ S, linearValue t (r i) (x i) ≤
      (1 + ∑ i ∈ S, defects (toL2 (x i)) (y i))/(4*t) := by
  have hd : DenseRange (fun u : ℕ → Test => fun i => into (u i)) :=
    DenseRange.piMap (f := fun _ : ℕ => (⇑into)) (fun _ => dense_into)
  refine hd.induction_on (p := fun g => ∑ i ∈ S, linearValue t (r i) (g i) ≤
    (1 + ∑ i ∈ S, defects (toL2 (g i)) (y i))/(4*t)) x ?_ ?_
  · apply isClosed_le
    · unfold linearValue
      fun_prop
    · unfold defects
      fun_prop
  · intro u
    simp only [toL2_into]
    exact linear_sum_bound ht r S hy u

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveFlat -/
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

abbrev flat : ℂ → ℝ := fun _ => 0
theorem flat_cont : ContinuousOn flat (closedBall 0 1) := continuousOn_const

theorem flat_weighted (x : H0) : weighted flat_cont x = toL2 x := by
  apply Lp.ext
  filter_upwards [multiply_ae flat_cont (toL2 x)] with z hz
  change multiply flat_cont (toL2 x) z = _
  rw [hz]
  simp [densityRoot,flat]

theorem unit_energy {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1)) (i : ℕ) :
    2*Real.pi * ‖unitMode hσ i‖^2 = minMax σ i := by
  have hp := rate_pos hσ i
  rw [unitMode,norm_smul,(mode_orthonormal hσ).norm_eq_one i,mul_one,Real.norm_eq_abs,
    sq_abs,inv_pow,Real.sq_sqrt (by positivity),minMax_eq hσ]
  field_simp

theorem flat_mode_value (t : ℝ) (i : ℕ) :
    linearValue t (minMax flat i) (unitMode flat_cont i) =
      Real.exp (-t * minMax flat i) := by
  rw [linearValue,unit_energy,← flat_weighted,
    show weighted flat_cont (unitMode flat_cont i) = areaMode flat_cont i from rfl,
    (area_orthonormal flat_cont).norm_eq_one i]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## WaveUpper -/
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

theorem flat_partial {t : ℝ} (ht : 0 < t) (S : Finset ℕ) :
    ∑ i ∈ S, Real.exp (-t * minMax flat i) ≤ 1/(4*t) := by
  have h := extension_sum_bound ht (minMax flat) S
    (area_orthonormal flat_cont) (unitMode flat_cont)
  simpa only [flat_mode_value,areaMode,flat_weighted,defects,sub_self,norm_zero,
    zero_mul,Finset.sum_const_zero,add_zero] using h

/-- The phase-space upper bound with the exact Euclidean disk area. -/
theorem flat_heat_upper {t : ℝ} (ht : 0 < t) : heat flat t ≤ 1/(4*t) := by
  obtain ⟨_,_,h⟩ := geometric_majorant flat_cont
  exact le_of_tendsto ((h t ht).1.hasSum) (Eventually.of_forall (flat_partial ht))

theorem sharp_uniform {σ : ℂ → ℝ} (hσ : ContinuousOn σ (closedBall 0 1))
    {M : ℝ} (hb : ∀ z ∈ D, σ z ≤ M) {t : ℝ} (ht : 0 < t) :
    heat σ t ≤ Real.exp (2*M)/(4*t) := by
  refine (heat_order hσ (σ := σ) (τ := shift flat M)
    (flat_cont.add continuousOn_const) (fun z hz => by simpa [flat,shift] using hb z hz) ht).trans ?_
  rw [heat_shifted flat_cont]
  refine (flat_heat_upper (mul_pos ht (Real.exp_pos _))).trans_eq ?_
  rw [Real.exp_neg]
  field_simp

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketFatou -/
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

theorem positive_fatou {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {c : ℕ → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (f n)) (hn : ∀ n w, 0 ≤ f n w)
    (h : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w)))
    (he : ∀ n, (∫ w, f n w) ≤ c n) (hc : Tendsto c atTop (𝓝 b)) :
    Integrable g ∧ (∫ w, g w) ≤ b := by
  have hm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae (f := f) atTop
      (fun n => (hi n).aestronglyMeasurable) (ae_of_all _ h)
  have hp : 0 ≤ᵐ[volume] g := ae_of_all _ fun w =>
    ge_of_tendsto (h w) (Eventually.of_forall (fun n => hn n w))
  have hb := ge_of_tendsto hc (Eventually.of_forall
    (fun n => (integral_nonneg (hn n)).trans (he n)))
  have hh : (∫⁻ w, ENNReal.ofReal (g w)) ≤ ENNReal.ofReal b := by
    let G (n : ℕ) (w : ℂ) := ENNReal.ofReal (f n w)
    have hG (n : ℕ) : AEMeasurable (G n) volume := (hi n).aemeasurable.ennreal_ofReal
    refine le_trans ?_ ((lintegral_liminf_le' hG).trans
      ((liminf_le_liminf ?_).trans (ENNReal.tendsto_ofReal hc).liminf_eq.le))
    · exact lintegral_mono fun w => (ENNReal.tendsto_ofReal (h w)).liminf_eq.ge
    · filter_upwards with n
      unfold G
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
        (ae_of_all _ (hn n))]
      exact ENNReal.ofReal_le_ofReal (he n)
  have hg : Integrable g := ⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr
    (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg hp] at hh
  exact ⟨hg,(ENNReal.ofReal_le_ofReal_iff hb).mp hh⟩

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketModulation -/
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

def localize (u : Test) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : Test :=
  ⟨u.val * f, (smooth u).mul hf,tsupport_mul_subset_left.trans (inside u)⟩

def phaseLinear (w : ℂ) : ℂ →L[ℝ] ℂ :=
  ((-2 * Real.pi) • (innerSL ℝ w)).smulRight Complex.I

theorem phase_formula (w z : ℂ) : phaseLinear w z = (↑(-2 * Real.pi * ⟪z,w⟫_ℝ) : ℂ) * Complex.I := by
  rw [real_inner_comm]
  simp only [phaseLinear,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,innerSL_apply,Complex.real_smul]

theorem phase_as_exp (w : ℂ) : wavePhase w = (fun z => Complex.exp (phaseLinear w z)) := by
  ext1 z
  rw [wavePhase,phase_formula]

theorem phase_smooth (w : ℂ) : ContDiff ℝ ∞ (wavePhase w) := by
  rw [phase_as_exp]
  exact (phaseLinear w).contDiff.cexp

def cosine (u : Test) (w : ℂ) := localize u (fun z => (wavePhase w z).re)
  (Complex.reCLM.contDiff.comp (phase_smooth w))

def sine (u : Test) (w : ℂ) := localize u (fun z => (wavePhase w z).im)
  (Complex.imCLM.contDiff.comp (phase_smooth w))

def packetSquare (u : Test) (v : Plain) (w : ℂ) :=
  ⟪v,values (cosine u w)⟫_ℝ^2 + ⟪v,values (sine u w)⟫_ℝ^2

theorem packet_transform (u v : Test) (w : ℂ) :
    packetSquare u (values v) w = waveDensity (localize u v.val (smooth v)).val w := by
  rw [packetSquare,packet_coefficient,packetRe,packetIm,← plane_values,← plane_values,
    ← plane_values,← plane_values,HarmonicMass.plane_inner,HarmonicMass.plane_inner,
    HarmonicMass.plane_inner,HarmonicMass.plane_inner]
  simp only [cosine,sine,localize,Pi.mul_apply,mul_left_comm,mul_assoc]

theorem packet_integral_test (u v : Test) (hu : ∀ z, |u.val z| ≤ 1) :
    (∫ w, packetSquare u (values v) w) ≤ ‖values v‖^2 := by
  simp_rw [packet_transform,wave_mass]
  have he : ‖values (localize u v.val (smooth v))‖ ≤ 1 * ‖values v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [values_ae v,values_ae (localize u v.val (smooth v))] with z hz hv
    rw [hz,hv]
    simp only [localize,Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hu z) (abs_nonneg _)
  rw [one_mul] at he
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketMass -/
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

theorem packet_nonneg (u : Test) (x : Plain) (w : ℂ) : 0 ≤ packetSquare u x w :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem packet_integral (u : Test) (hu : ∀ z, |u.val z| ≤ 1) (x : H0) :
    Integrable (packetSquare u (toL2 x)) ∧
      (∫ w, packetSquare u (toL2 x) w) ≤ ‖toL2 x‖^2 := by
  obtain ⟨X,hX,h⟩ := mem_closure_iff_seq_limit.mp (dense_into x)
  choose v hv using hX
  have ht : Tendsto (fun n => values (v n)) atTop (𝓝 (toL2 x)) := by
    have he := (toL2.continuous.tendsto x).comp h
    refine he.congr' (Eventually.of_forall fun n => ?_)
    rw [Function.comp_apply,← hv n,toL2_into]
  refine positive_fatou (f := fun n => packetSquare u (values (v n))) ?_
    (fun n => packet_nonneg u _) ?_ (fun n => packet_integral_test u (v n) hu) (ht.norm.pow 2)
  · intro n
    change Integrable (packetSquare u (values (v n)))
    rw [show packetSquare u (values (v n)) = _ from funext (packet_transform u (v n))]
    exact wave_integrable (compact (localize u (v n).val (smooth (v n)))) (smooth _)
  · intro w
    exact ((ht.inner tendsto_const_nhds).pow 2).add ((ht.inner tendsto_const_nhds).pow 2)

theorem packet_mode (u : Test) (hu : ∀ z, |u.val z| ≤ 1) (i : ℕ) :
    Integrable (packetSquare u (areaMode flat_cont i)) ∧
      (∫ w, packetSquare u (areaMode flat_cont i) w) ≤ 1 := by
  have h := packet_integral u hu (unitMode flat_cont i)
  rw [← flat_weighted,show weighted flat_cont (unitMode flat_cont i) =
    areaMode flat_cont i from rfl,(area_orthonormal flat_cont).norm_eq_one i,one_pow] at h
  exact h

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketMoments -/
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

theorem test_mass_sum (u : Test) :
    HasSum (fun i => ⟪areaMode flat_cont i, values u⟫_ℝ^2) (‖values u‖^2) := by
  have hs : ∀ᵐ z ∂volume, z ∉ D → values u z = 0 := by
    filter_upwards [values_ae u] with z hz h
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport (fun h' => h (inside u h'))
  have h := (area_expansion flat_cont _ hs).mapL (innerSL ℝ (values u))
  simp only [innerSL_apply,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun i => by rw [sq,real_inner_comm (values u)]

theorem test_mode_identity (u : Test) (i : ℕ) :
    minMax flat i * ⟪areaMode flat_cont i, values u⟫_ℝ^2 =
      2*Real.pi * ⟪into u, modeVec flat_cont i⟫_ℝ^2 := by
  have h := (unit_weak flat_cont i).2 u
  rw [← show areaMode flat_cont i = weighted flat_cont (unitMode flat_cont i) from rfl,
    flat_weighted,toL2_into,unitMode,real_inner_smul_left,real_inner_comm] at h
  have h' := congrArg (fun x : ℝ => x^2) h
  have hr := rate_pos flat_cont i
  simp only [mul_pow,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi*rate flat_cont i),
    minMax_eq flat_cont] at h'
  rw [minMax_eq flat_cont]
  field_simp at h' ⊢
  nlinarith

theorem test_energy_sum (u : Test) :
    HasSum (fun i => minMax flat i * ⟪areaMode flat_cont i, values u⟫_ℝ^2) (energyForm u) := by
  simp_rw [test_mode_identity]
  exact (parseval_mode flat_cont (into u)).mul_left (2*Real.pi)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketPhase -/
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

theorem phase_deriv (w z v : ℂ) :
    fderiv ℝ (wavePhase w) z v = wavePhase w z * phaseLinear w v := by
  rw [phase_as_exp,((phaseLinear w).hasFDerivAt.cexp).fderiv]
  rfl

def omega (w v : ℂ) := -2*Real.pi * ⟪v,w⟫_ℝ

theorem phase_real_deriv (w z v : ℂ) :
    fderiv ℝ (fun z => (wavePhase w z).re) z v =
      -(wavePhase w z).im * omega w v := by
  have hh := ((phase_smooth w).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (Complex.reCLM ∘ wavePhase w) z v = _
  rw [(Complex.reCLM.hasFDerivAt.comp z hh).fderiv,ContinuousLinearMap.comp_apply,
    phase_deriv,phase_formula]
  simp [omega]

theorem phase_imag_deriv (w z v : ℂ) :
    fderiv ℝ (fun z => (wavePhase w z).im) z v =
      (wavePhase w z).re * omega w v := by
  have hh := ((phase_smooth w).differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (Complex.imCLM ∘ wavePhase w) z v = _
  rw [(Complex.imCLM.hasFDerivAt.comp z hh).fderiv,ContinuousLinearMap.comp_apply,
    phase_deriv,phase_formula]
  simp [omega]

theorem phase_one (w z : ℂ) : (wavePhase w z).re^2 + (wavePhase w z).im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,wavePhase,Complex.norm_exp]
  simp

theorem omega_square (w : ℂ) : omega w 1 ^ 2 + omega w Complex.I ^ 2 = kinetic w := by
  simp [omega,kinetic,Complex.sq_norm,Complex.normSq_apply]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketPointwise -/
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

theorem localized_deriv (u : Test) (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (z v : ℂ) :
    fderiv ℝ (localize u f hf).val z v =
      u.val z * fderiv ℝ f z v + f z * fderiv ℝ u.val z v := by
  change fderiv ℝ (fun y => u.val y * f y) z v = _
  rw [fderiv_fun_mul ((smooth u).differentiable (by simp) z) (hf.differentiable (by simp) z)]
  rfl

theorem localized_energy (u : Test) (w z v : ℂ) :
    direction (cosine u w).val v z ^ 2 + direction (sine u w).val v z ^ 2 =
      direction u.val v z ^ 2 + omega w v ^ 2 * (u.val z)^2 := by
  unfold direction cosine sine
  rw [localized_deriv,localized_deriv,phase_real_deriv,phase_imag_deriv]
  linear_combination ((fderiv ℝ u.val z v)^2 + omega w v ^ 2 * (u.val z)^2) * phase_one w z

def squareEnergy (u : Test) (z : ℂ) :=
  direction u.val 1 z ^ 2 + direction u.val Complex.I z ^ 2

theorem squareEnergy_integrable (u : Test) : IntegrableOn (squareEnergy u) D := by
  have h : Continuous (squareEnergy u) :=
    ((direction_smooth (smooth u) 1).continuous.pow 2).add
      ((direction_smooth (smooth u) Complex.I).continuous.pow 2)
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
    ball_subset_closedBall

theorem squareEnergy_integral (u : Test) : (∫ z in D, squareEnergy u z) = energyForm u := by
  rw [energy_identity]
  simp only [squareEnergy,direction,sq]

theorem squareEnergy_packet (u : Test) (w z : ℂ) :
    squareEnergy (cosine u w) z + squareEnergy (sine u w) z =
      squareEnergy u z + kinetic w * (u.val z)^2 := by
  unfold squareEnergy
  rw [add_add_add_comm,localized_energy,localized_energy,← omega_square]
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketEnergy -/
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

theorem packet_mass (u : Test) (w : ℂ) :
    ‖values (cosine u w)‖^2 + ‖values (sine u w)‖^2 = ‖values u‖^2 := by
  have h (v : Test) : IntegrableOn (fun z => v.val z^2) D :=
    (((smooth v).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [← plain_identity,← plain_identity,← plain_identity,← integral_add (h _) (h _)]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  change (u.val z * (wavePhase w z).re)^2 + (u.val z * (wavePhase w z).im)^2 = _
  rw [mul_pow,mul_pow,← mul_add,phase_one,mul_one]

theorem packet_energy (u : Test) (w : ℂ) :
    energyForm (cosine u w) + energyForm (sine u w) =
      energyForm u + kinetic w * ‖values u‖^2 := by
  have h : IntegrableOn (fun z => u.val z^2) D :=
    (((smooth u).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [← squareEnergy_integral,← squareEnergy_integral,← integral_add
    (squareEnergy_integrable _) (squareEnergy_integrable _)]
  simp_rw [squareEnergy_packet]
  rw [integral_add (squareEnergy_integrable _) (h.const_mul _),integral_const_mul,
    squareEnergy_integral,plain_identity]

theorem packet_mass_sum (u : Test) (w : ℂ) :
    HasSum (fun i => packetSquare u (areaMode flat_cont i) w) (‖values u‖^2) := by
  rw [← packet_mass u w]
  exact (test_mass_sum (cosine u w)).add (test_mass_sum (sine u w))

theorem packet_energy_sum (u : Test) (w : ℂ) :
    HasSum (fun i => minMax flat i * packetSquare u (areaMode flat_cont i) w)
      (energyForm u + kinetic w * ‖values u‖^2) := by
  rw [← packet_energy u w]
  simp only [packetSquare,mul_add]
  exact (test_energy_sum (cosine u w)).add (test_energy_sum (sine u w))

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketSum -/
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

def packetHeat (u : Test) (t : ℝ) (i : ℕ) (w : ℂ) :=
  Real.exp (-t * minMax flat i) * packetSquare u (areaMode flat_cont i) w

theorem packetHeat_nonneg (u : Test) (t : ℝ) (i : ℕ) (w : ℂ) : 0 ≤ packetHeat u t i w :=
  mul_nonneg (Real.exp_pos _).le (packet_nonneg _ _ _)

theorem packetHeat_sum (u : Test) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Summable (fun i => packetHeat u t i w) := by
  apply Summable.of_nonneg_of_le (fun i => packetHeat_nonneg u t i w) _ (packet_mass_sum u w).summable
  intro i
  apply mul_le_of_le_one_left (packet_nonneg _ _ _)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
    (minMax_pos flat_cont i).le)

theorem packetHeat_lower (u : Test) {t : ℝ} (ht : 0 < t) (w : ℂ) :
    symbol t w * (‖values u‖^2 - t*energyForm u) ≤ ∑' i, packetHeat u t i w := by
  have h := ((((packet_mass_sum u w).mul_left (1+t*kinetic w)).sub
    ((packet_energy_sum u w).mul_left t))).mul_left (symbol t w)
  rw [show (1+t*kinetic w)*‖values u‖^2 - t*(energyForm u + kinetic w*‖values u‖^2) =
    ‖values u‖^2 - t*energyForm u by ring] at h
  apply hasSum_le _ h (packetHeat_sum u ht w).hasSum
  intro i
  have he := Real.add_one_le_exp (t*kinetic w - t*minMax flat i)
  have hh := mul_le_mul_of_nonneg_left he (symbol_nonneg t w)
  unfold symbol at hh
  rw [← Real.exp_add,show -t*kinetic w + (t*kinetic w - t*minMax flat i) =
    -t*minMax flat i by ring] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (packet_nonneg u (areaMode flat_cont i) w))
  unfold symbol
  exact le_of_eq (by ring)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## PacketLower -/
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

theorem packetHeat_total (u : Test) (hu : ∀ z, |u.val z| ≤ 1) {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => ∑' i, packetHeat u t i w) ∧
      (∫ w, ∑' i, packetHeat u t i w) ≤ heat flat t := by
  have hi (i : ℕ) : Integrable (packetHeat u t i) :=
    (packet_mode u hu i).1.const_mul _
  have he (i : ℕ) : (∫ w, packetHeat u t i w) ≤ Real.exp (-t * minMax flat i) := by
    unfold packetHeat
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (packet_mode u hu i).2
  obtain ⟨_,_,h⟩ := geometric_majorant flat_cont
  refine positive_fatou (f := fun n w => ∑ i ∈ Finset.range n, packetHeat u t i w)
    (c := fun n => ∑ i ∈ Finset.range n, Real.exp (-t * minMax flat i))
    (fun n => integrable_finset_sum _ (fun i _ => hi i))
    (fun n w => Finset.sum_nonneg (fun i _ => packetHeat_nonneg u t i w))
    (fun w => (packetHeat_sum u ht w).hasSum.tendsto_sum_nat) ?_
    (h t ht).1.hasSum.tendsto_sum_nat
  intro n
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_le_sum fun i _ => he i

theorem localized_lower (u : Test) (hu : ∀ z, |u.val z| ≤ 1) {t : ℝ} (ht : 0 < t) :
    (‖values u‖^2 - t*energyForm u)/(4*Real.pi*t) ≤ heat flat t := by
  obtain ⟨hi,he⟩ := packetHeat_total u hu ht
  have h := integral_mono ((symbol_integrable ht).mul_const _) hi (packetHeat_lower u ht)
  rw [integral_mul_const,symbol_integral ht,one_div,inv_mul_eq_div] at h
  exact h.trans he

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimCutoff -/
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

variable {s : ℝ}

def slack (z : ℂ) := 1 - ‖z‖^2

def ramp (s : ℝ) (z : ℂ) := s⁻¹ * slack z - 1

theorem slack_smooth : ContDiff ℝ ∞ slack :=
  contDiff_const.sub (ContDiff.norm_sq ℝ contDiff_id)

theorem ramp_smooth (s : ℝ) : ContDiff ℝ ∞ (ramp s) :=
  (contDiff_const.mul slack_smooth).sub contDiff_const

theorem ramp_out (hs : 0 < s) {z : ℂ} (hz : z ∉ D) : ramp s z < 0 := by
  rw [D,mem_ball_zero_iff,not_lt] at hz
  have h : slack z ≤ 0 := by unfold slack; nlinarith
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans_lt zero_lt_one)

def rimTest (hs : 0 < s) : Test := by
  refine ⟨Real.smoothTransition ∘ ramp s,Real.smoothTransition.contDiff.comp (ramp_smooth s),?_⟩
  refine (closure_minimal ?_ (isClosed_le (continuous_const (y := (0:ℝ))) (ramp_smooth s).continuous)).trans ?_
  · intro z hz
    by_contra h
    exact hz (Real.smoothTransition.zero_of_nonpos (le_of_not_ge h))
  · intro z hz
    by_contra h
    exact (ramp_out hs h).not_ge hz

theorem rim_bound (hs : 0 < s) (z : ℂ) : |(rimTest hs).val z| ≤ 1 := by
  change |Real.smoothTransition _| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

def core (s : ℝ) := ball (0:ℂ) (Real.sqrt (1-2*s))

theorem core_subset (hs : 0 < s) : core s ⊆ D :=
  ball_subset_ball (Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩)

theorem core_ramp (hs : 0 < s) {z : ℂ} (hz : z ∈ core s) : 1 < ramp s z := by
  rw [core,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg z)] at hz
  rw [ramp,lt_sub_iff_add_lt,lt_inv_mul_iff₀ hs,slack]
  linarith

theorem rim_core (hs : 0 < s) {z : ℂ} (hz : z ∈ core s) :
    (rimTest hs).val =ᶠ[𝓝 z] (fun _ => 1) := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact Real.smoothTransition.one_of_one_le (core_ramp hs hy).le

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimArea -/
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

variable {s : ℝ}

theorem core_area (h : s ≤ 1/2) : volume.real (core s) = (1-2*s)*Real.pi := by
  rw [Measure.real,core,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt (by linarith)]
  simp

theorem rim_area (hs : 0 < s) (h : s ≤ 1/2) :
    volume.real (D \ core s) = 2*s*Real.pi := by
  have he : volume.real D = Real.pi := by simp [Measure.real,D]
  rw [measureReal_diff (core_subset hs) (show MeasurableSet (core s) from measurableSet_ball) (measure_ball_lt_top.ne),he,core_area h]
  ring

theorem rim_mass (hs : 0 < s) (h : s ≤ 1/2) :
    (1-2*s)*Real.pi ≤ ‖values (rimTest hs)‖^2 := by
  have hi : IntegrableOn (fun z => (rimTest hs).val z ^ 2) D :=
    ((((smooth (rimTest hs)).continuous.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedBall (0:ℂ) 1)).mono_set ball_subset_closedBall
  rw [← plain_identity,← core_area h]
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (core_subset hs).eventuallyLE)
  rw [setIntegral_congr_fun (g := fun _ => (1:ℝ)) (show MeasurableSet (core s) from measurableSet_ball)
    (fun z hz => by dsimp; rw [(rim_core hs hz).eq_of_nhds,one_pow]),setIntegral_const,smul_eq_mul,mul_one]

theorem rim_energy_integral (hs : 0 < s) :
    (∫ z in D \ core s, squareEnergy (rimTest hs) z) = energyForm (rimTest hs) := by
  rw [integral_diff (show MeasurableSet (core s) from measurableSet_ball) (squareEnergy_integrable _) (core_subset hs),
    squareEnergy_integral]
  have he (z : ℂ) (hz : z ∈ core s) : squareEnergy (rimTest hs) z = 0 := by
    simp [squareEnergy,direction,(rim_core hs hz).fderiv_eq]
  rw [setIntegral_congr_fun (show MeasurableSet (core s) from measurableSet_ball) he,integral_zero,sub_zero]

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimDerivative -/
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

variable {s : ℝ}

theorem transition_bound :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ x : ℝ, ‖fderiv ℝ Real.smoothTransition x‖ ≤ E := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨E,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 E,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact le_max_left _ _
  by_cases hy : 1 < x
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hy] with y hy'
      exact Real.smoothTransition.one_of_one_le hy'.le
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact le_max_left _ _
  exact (h x ⟨le_of_not_gt hx,le_of_not_gt hy⟩).trans (le_max_right _ _)

theorem ramp_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (hs : 0 < s) (z : ℂ), z ∈ D →
      ‖fderiv ℝ (rimTest hs).val z‖ ≤ K/s := by
  obtain ⟨E,he,hE⟩ := transition_bound
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (slack_smooth.continuous_fderiv (by simp)).continuousOn
  have hb := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  refine ⟨E*B,mul_nonneg he hb,fun s hs z hz => ?_⟩
  have hr : ‖fderiv ℝ (ramp s) z‖ ≤ s⁻¹*B := by
    unfold ramp
    rw [fderiv_sub_const,fderiv_const_mul (slack_smooth.differentiable (by simp) z),
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_left (hB _ (ball_subset_closedBall hz)) (by positivity)
  change ‖fderiv ℝ (Real.smoothTransition ∘ ramp s) z‖ ≤ _
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [fderiv_comp z (ht.differentiable (by simp) _)
    ((ramp_smooth s).differentiable (by simp) z)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hE _) hr (norm_nonneg _) he).trans_eq ?_)
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimEnergy -/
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

variable {s : ℝ}

theorem energy_point_bound (u : Test) (z : ℂ) {A : ℝ} (h : ‖fderiv ℝ u.val z‖ ≤ A) :
    ‖squareEnergy u z‖ ≤ 2*A^2 := by
  have hd (v : ℂ) (hv : ‖v‖ = 1) : direction u.val v z ^ 2 ≤ A^2 := by
    have he := (fderiv ℝ u.val z).le_opNorm v
    rw [hv,mul_one,Real.norm_eq_abs] at he
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he.trans h) 2
  rw [squareEnergy,Real.norm_eq_abs,abs_of_nonneg (by positivity),two_mul]
  exact add_le_add (hd _ norm_one) (hd _ Complex.norm_I)

theorem rim_energy : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (hs : 0 < s), s ≤ 1/2 →
    energyForm (rimTest hs) ≤ C/s := by
  obtain ⟨K,_,hk⟩ := ramp_bound
  refine ⟨4*K^2*Real.pi,by positivity,fun s hs h => ?_⟩
  have hm : volume (D \ core s) < ⊤ := lt_of_le_of_lt (measure_mono diff_subset)
    measure_ball_lt_top
  have hb := norm_setIntegral_le_of_norm_le_const (f := squareEnergy (rimTest hs))
    hm (fun z hz => energy_point_bound _ z (hk s hs z hz.1))
  rw [rim_energy_integral hs,rim_area hs h,Real.norm_eq_abs] at hb
  refine (le_abs_self _).trans (hb.trans_eq ?_)
  field_simp
  ring

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimLeading -/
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

variable {s : ℝ}

theorem flat_approximation : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/4 →
    0 ≤ 1/4 - t*heat flat t ∧ 1/4 - t*heat flat t ≤ K*Real.sqrt t := by
  obtain ⟨C,hC,h⟩ := rim_energy
  refine ⟨(2*Real.pi+C)/(4*Real.pi),by positivity,fun t ht ht' => ?_⟩
  have hs := Real.sqrt_pos_of_pos ht
  have hb : Real.sqrt t ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he : t*(C/Real.sqrt t) = C*Real.sqrt t := by
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  have hv := (div_le_iff₀ (by positivity : 0 < 4*Real.pi*t)).mp
    (localized_lower (rimTest hs) (rim_bound hs) ht)
  have hw := mul_le_mul_of_nonneg_left (h _ hs hb) ht.le
  rw [he] at hw
  constructor
  · have hh := (le_div_iff₀ (by positivity)).mp (flat_heat_upper ht)
    linarith
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [rim_mass hs hb]

theorem flat_leading :
    Tendsto (fun t => t*heat flat t) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  obtain ⟨K,_,hk⟩ := flat_approximation
  have ht : Tendsto (fun t => (1:ℝ)/4 - t*heat flat t) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => K*Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul K
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ 1/4 - t*heat flat t ∧
        1/4 - t*heat flat t ≤ K*Real.sqrt t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t h h'
      exact hk t h h'.le
    exact squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2) hu
  simpa only [sub_sub_cancel,sub_zero] using ht.const_sub ((1:ℝ)/4)

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimRemainder -/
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

variable {s : ℝ}

open Asymptotics

theorem flat_remainder :
    (fun t : ℝ => heat flat t - 1/(4*t)) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(1/2:ℝ))) := by
  obtain ⟨K,_,hk⟩ := flat_approximation
  apply IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht h'
  have hp : 0 < t := ht
  have hd := (hk t ht h'.le).2
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (flat_heat_upper hp)),neg_sub,
    Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,show t * (1/(4*t)) = 1/4 by field_simp,
    show t * (K*(Real.sqrt t)⁻¹) = K*Real.sqrt t by
      field_simp
      rw [Real.sq_sqrt hp.le]]
  exact hd

theorem flat_estimate :
    remainderEstimate (1/4) 0 0 (heat flat) (-(1/2)) := by
  have h : hasExpansion (heat flat) (1/4) 0 0 (-(1/2)) := by
    unfold hasExpansion
    simp only [zero_div,add_zero,show ∀ t : ℝ, 1/4/t = 1/(4*t) from fun t => by ring]
    exact flat_remainder
  simpa using h.estimate

def flatMellin := _root_.mellin (subtracted (1/4) 0 0 (heat flat))

theorem flatMellin_analytic {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ flatMellin z := by
  obtain ⟨K,_,h⟩ := heat_large flat_cont
  refine remainder_analytic (1/4) 0 0 (K := K) (minMax_pos flat_cont 0)
    (fun _ ht => (heat_derivative flat_cont ht).1.continuousAt.continuousWithinAt)
    (fun t ht => ?_) flat_estimate (by rwa [neg_neg])
  rw [Real.norm_eq_abs,abs_of_pos (heat_positive flat_cont (zero_lt_one.trans_le ht))]
  exact h t ht

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## RimPole -/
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

variable {s : ℝ}

def flatExtension := regularized (1/4) 0 0 (heat flat)

theorem flatExtension_agrees {z : ℂ} (hz : 1 < z.re) : flatExtension z = zeta flat z :=
  regularized_heat _ _ _ flat_cont hz

theorem flatExtension_meromorphic :
    MeromorphicOn flatExtension {z : ℂ | 1/2 < z.re} :=
  fun _ hz => regularized_meromorphic _ _ _ (flatMellin_analytic hz)

theorem flatExtension_analytic {z : ℂ} (hz : 1/2 < z.re) (hn : z ≠ 1) :
    AnalyticAt ℂ flatExtension z := by
  refine regularized_analytic _ _ _ (flatMellin_analytic hz) hn ?_
  intro he
  rw [he] at hz
  norm_num at hz

def cancelled (z : ℂ) :=
  ((z-1)*flatMellin z + 1/4) * (Complex.Gamma z)⁻¹

theorem cancelled_analytic {z : ℂ} (hz : 1/2 < z.re) : AnalyticAt ℂ cancelled z :=
  (((analyticAt_id.fun_sub analyticAt_const).fun_mul
    (flatMellin_analytic hz)).fun_add analyticAt_const).fun_mul (reciprocal_analytic z)

theorem cancelled_agrees {z : ℂ} (hn : z ≠ 1) :
    (z-1)*flatExtension z = cancelled z := by
  have h : z-1 ≠ 0 := sub_ne_zero.mpr hn
  simp only [flatExtension,regularized,finitePart,zero_div,add_zero,zero_mul,cancelled,flatMellin]
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ h]

theorem cancelled_one : cancelled 1 = 1/4 := by simp [cancelled,Complex.Gamma_one]

theorem flat_residue : Tendsto (fun z : ℂ => (z-1)*flatExtension z)
    (𝓝[≠] 1) (𝓝 (1/4)) := by
  have h := (cancelled_analytic (by norm_num : 1/2 < (1:ℂ).re)).continuousAt
  rw [← cancelled_one]
  apply h.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (cancelled_agrees hz).symm

end DiskDet.Sobolev.DirichletHeat

end
end

/-! ## TestedMultiplier -/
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

theorem amplitude_bound (u : Test) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖u.val z‖ ≤ K := by
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (smooth u).continuous.continuousOn
  refine ⟨max 0 K,le_max_left _ _,fun z => ?_⟩
  by_cases hz : z ∈ D
  · exact (h z (ball_subset_closedBall hz)).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (inside u h')),norm_zero]
  exact le_max_left _ _

theorem test_mem (u : Test) (x : Plain) : MemLp (fun z => u.val z * x z) 2 volume := by
  obtain ⟨K,_,h⟩ := amplitude_bound u
  refine (Lp.memLp x).of_le_mul
    ((smooth u).continuous.aestronglyMeasurable.mul (Lp.memLp x).1) (c := K) ?_
  exact ae_of_all _ fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

def testProduct (u : Test) : Plain →ₗ[ℝ] Plain where
  toFun x := (test_mem u x).toLp _
  map_add' x y := by
    refine (MemLp.toLp_congr (test_mem u (x+y)) ((test_mem u x).add (test_mem u y)) ?_).trans
      (MemLp.toLp_add _ _)
    filter_upwards [Lp.coeFn_add x y] with z hz
    rw [hz,Pi.add_apply,Pi.add_apply,mul_add]
  map_smul' c x := by
    refine (MemLp.toLp_congr (test_mem u (c • x)) ((test_mem u x).const_smul c) ?_).trans
      (MemLp.toLp_const_smul _ _)
    filter_upwards [Lp.coeFn_smul c x] with z hz
    simp only [hz,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem test_mul_ae (u : Test) (v : Plain) :
    ⇑(testProduct u v) =ᵐ[volume] fun z => u.val z * v z := (test_mem u v).coeFn_toLp

theorem test_mul_cont (u : Test) : Continuous (testProduct u) := by
  obtain ⟨K,_,h⟩ := amplitude_bound u
  suffices hh : ∀ v, ‖testProduct u v‖ ≤ K*‖v‖ from
    ((testProduct u).mkContinuous K hh).continuous
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [test_mul_ae u v] with z hz
  rw [hz,norm_mul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

end DiskDet.Sobolev.DirichletHeat

end
end
