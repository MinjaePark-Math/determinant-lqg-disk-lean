import DiskDet.MarkedRadialMoments

/-! ## RecoverySubcriticalBias -/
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
local instance probStdPalmInverseMoment : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountPalmInverseMoment : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

/-! Perimeter bias for the full subcritical three-mark radial construction. -/
open RadialWeak
local instance biasCompact : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1


variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem sub_agree (h : a^2 < 2) : sub_limit ha hb =ᵐ[Pstd] RadialMeasure.limit h := by
  have ht (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨u,hu,he⟩ := sub_converges ha hb radiusAt ht radius_limit id strictMono_id
  obtain ⟨k,hk,hf⟩ := RadialMeasure.converges h radiusAt ht radius_limit u hu
  filter_upwards [he,hf] with x hx hy
  exact tendsto_nhds_unique (hx.comp hk.tendsto_atTop) hy

theorem sub_perimeter_moment :
    Integrable (fun x => markedMass ha hb x ^ (4/a^2 - 2)) Pstd ∧
      0 < ∫ x, markedMass ha hb x ^ (4/a^2 - 2) ∂Pstd := by
  let p := 4/a^2 - 2
  have hs := sq_pos_of_pos ha
  have hi : Integrable (fun x => markedMass ha hb x ^ p) Pstd := by
    by_cases h : a^2 < 2
    · apply (MarkedRadial.perimeter_moment h hs).1.congr
      filter_upwards [sub_agree ha hb h] with x hx
      unfold markedMass sub_inserted perimeter inserted
      rw [hx]
    have hp : p ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))
    have hl : -1 ≤ p := by
      have h1 : 1 ≤ 4/a^2 := (le_div_iff₀ hs).mpr (by nlinarith)
      unfold p
      linarith
    apply ((sub_inverse_integrable ha hb).add (integrable_const (1 : ℝ))).mono'
      ((marked_meas ha hb).pow_const p).aestronglyMeasurable
    filter_upwards [marked_pos ha hb] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    rcases le_total (markedMass ha hb x) 1 with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h1 hl).trans
        (by rw [Real.rpow_neg_one]; exact le_add_of_nonneg_right zero_le_one)
    · exact (Real.rpow_le_rpow_of_exponent_le h1 hp).trans
        (by rw [Real.rpow_zero]; exact le_add_of_nonneg_left (inv_nonneg.mpr hx.le))
  refine ⟨hi,?_⟩
  have hp : ∀ᵐ x ∂Pstd, 0 < markedMass ha hb x ^ p :=
    (marked_pos ha hb).mono fun _ h => Real.rpow_pos_of_pos h _
  apply lt_of_le_of_ne (integral_nonneg_of_ae (hp.mono fun _ h => h.le))
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h => h.le) hi).mp h0.symm
  obtain ⟨x,hx,heq⟩ := (hp.and hz).exists
  exact hx.ne' heq

def sub_bias := DiskDet.Boundary.perimeterBias Pstd
  (fun x => (markedMass ha hb x).toNNReal) a

def sub_tilt := (Pstd).withDensity (sub_bias ha hb)

theorem measurable_sub_bias : Measurable (sub_bias ha hb) := by
  have hm := marked_meas ha hb
  unfold sub_bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  fun_prop

theorem sub_normalizer :
      (∫⁻ x, (((markedMass ha hb x).toNNReal ^ (4 / a^2 - 2) : NNReal) : ℝ≥0∞) ∂Pstd) =
        ENNReal.ofReal (∫ x, (markedMass ha hb x) ^ (4 / a^2 - 2) ∂Pstd) := by
  have hi := (sub_perimeter_moment ha hb).1
  have hnn (x : Ω) : 0 ≤ markedMass ha hb x := ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => Real.rpow_nonneg (hnn x) _)]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [ENNReal.ofReal, Real.toNNReal_rpow_of_nonneg (hnn x)]

theorem sub_tilt_probability : IsProbabilityMeasure (sub_tilt ha hb) := by
  have hp := (sub_perimeter_moment ha hb).2
  have hm : Measurable (markedMass ha hb) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (sub_inserted_measurable ha hb)).ennreal_toReal
  have he := sub_normalizer ha hb
  exact DiskDet.Boundary.perimeterBias_isProbability _ hm.real_toNNReal a
    (he.symm ▸ (ENNReal.ofReal_pos.mpr hp).ne') (he.symm ▸ ENNReal.ofReal_ne_top)

theorem sub_density_bounds :
    ∀ᵐ x ∂Pstd, sub_bias ha hb x ≠ 0 ∧ sub_bias ha hb x ≠ ⊤ := by
  have hp := (sub_perimeter_moment ha hb).2
  have he := sub_normalizer ha hb
  filter_upwards [sub_finite_positive ha hb] with x hx
  have h0 : 0 < (markedMass ha hb x).toNNReal :=
    Real.toNNReal_pos.mpr (ENNReal.toReal_pos hx.1.ne' hx.2.1.ne)
  unfold sub_bias DiskDet.Boundary.perimeterBias DiskDet.Boundary.normalize
  rw [he]
  exact ⟨(ENNReal.div_pos_iff.mpr ⟨ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos h0).ne',
    ENNReal.ofReal_ne_top⟩).ne', ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr hp).ne'⟩

theorem sub_tilt_equivalent : ae (sub_tilt ha hb) = ae Pstd := by
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' (measurable_sub_bias ha hb).aemeasurable
      ((sub_density_bounds ha hb).mono fun _ h => h.1)).ae_le

theorem sub_reweight {b : ℝ} (h₀ : 0 < b) (h₁ : b < 2) :
    (sub_tilt ha hb).withDensity (fun x => sub_bias h₀ h₁ x / sub_bias ha hb x) = sub_tilt h₀ h₁ :=
  DiskDet.Boundary.ratio_reweights _ (measurable_sub_bias ha hb) (measurable_sub_bias h₀ h₁)
    ((sub_density_bounds ha hb).mono fun _ h => h.1) ((sub_density_bounds ha hb).mono fun _ h => h.2)

end DiskDet.TripleAction

end
end

/-! ## RootedObservation -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootObs : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootObs : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootObs : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Rooting the random circle measure without normalizing each sample. -/
def rootJoint (μ : Ω → FiniteMeasure B) : Measure (Ω × B) :=
  (Pstd).bind fun x => (μ x : Measure B).map (Prod.mk x)

theorem root_kernel_meas {μ : Ω → FiniteMeasure B} (hm : Measurable μ) :
    Measurable (fun x => (μ x : Measure B).map (Prod.mk x)) := by
  let κ : Kernel Ω B := ⟨fun x => μ x,measurable_subtype_coe.comp hm⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.map_apply measurable_prodMk_left hs]
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs
    (fun x => (μ x).property)

theorem root_joint_int {μ : Ω → FiniteMeasure B} (hm : Measurable μ)
    {F : Ω × B → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F p ∂rootJoint μ) = ∫⁻ x, ∫⁻ z, F (x,z) ∂(μ x : Measure B) ∂Pstd := by
  rw [rootJoint,Measure.lintegral_bind (root_kernel_meas hm).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun x => lintegral_map hf measurable_prodMk_left

theorem root_int_meas {μ : Ω → FiniteMeasure B} (hm : Measurable μ)
    {F : Ω × B → ℝ≥0∞} (hf : Measurable F) :
    Measurable (fun x => ∫⁻ z, F (x,z) ∂(μ x : Measure B)) := by
  simpa only [Function.comp_def,lintegral_map hf measurable_prodMk_left] using
    (Measure.measurable_lintegral hf).comp (root_kernel_meas hm)

theorem root_probability {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    IsProbabilityMeasure (rootJoint (sub_limit ha hb)) := by
  constructor
  have h := congrArg (fun μ : Measure B => μ univ) (sub_intensity ha hb)
  dsimp only at h
  rw [Measure.bind_apply MeasurableSet.univ (sub_limit_meas ha hb).aemeasurable,measure_univ] at h
  rw [rootJoint,Measure.bind_apply MeasurableSet.univ
    (root_kernel_meas (sub_measurable_limit ha hb)).aemeasurable]
  simpa only [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ] using h

structure Probes where
  z : ℕ → B → ℂ
  cont : ∀ j, Continuous (z j)
  inside : ∀ j w, ‖z j w‖ < 1

namespace Probes
variable (T : Probes)
def seen (p : Ω × B) : B × Ω := (p.2,fun j => obs (T.z j p.2) p.1)

def cleared (a r : ℝ) (p : Ω × B) : B × Ω :=
  (p.2,fun j => obs (T.z j p.2) p.1 - a/2 * K (T.z j p.2) (ray r p.2))

theorem measurable_obs (j : ℕ) : Measurable (fun p : Ω × B => obs (T.z j p.2) p.1) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  apply Continuous.stronglyMeasurable
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i |>.comp continuous_fst).smul
    ((continuous_mode i).comp ((T.cont j).comp continuous_snd))

theorem seen_meas : Measurable T.seen :=
  measurable_snd.prodMk (measurable_pi_lambda _ T.measurable_obs)

theorem cleared_meas (a r : ℝ) : Measurable (T.cleared a r) := by
  refine measurable_snd.prodMk (measurable_pi_lambda _ fun j => (T.measurable_obs j).sub ?_)
  have := T.cont j
  unfold K ray
  fun_prop

theorem cont_obs {x : Ω} (hx : x ∉ exceptional) (j : ℕ) :
    Continuous (fun z => obs (T.z j z) x) := by
  have hw : Summable (fun i => x i ^ 2 * ‖planeMode i‖ ^ 2) :=
    by_contra fun h => hx (subset_toMeasurable _ _ h)
  have hc : ContinuousOn (field x) (Metric.ball 0 1) := by
    apply (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (field_locally hw)).continuousOn
    filter_upwards with s
    exact (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_mode i)).continuousOn
  exact (hc.comp_continuous (T.cont j) (fun w => mem_ball_zero_iff.mpr (T.inside j w))).congr
    (fun w => (obs_eq hx (T.inside j w)).symm)

abbrev Times := Set.Icc (0:ℝ) 1

theorem cont_clear (a : ℝ) {x : Ω} (hx : x ∉ exceptional) :
    Continuous (fun p : Times × B => T.cleared a p.1 (x,p.2)) := by
  refine continuous_snd.prodMk (continuous_pi fun j =>
    ((T.cont_obs hx j).comp continuous_snd).sub (continuous_const.mul ?_))
  have hne (p : Times × B) : ‖1 - T.z j p.2 * conj (ray p.1 p.2)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro e
    have h := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_conj,ray,radial_norm p.1.property.1] at h
    exact (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) p.1.property.2)
      (T.inside j p.2)).ne h.symm
  unfold K
  refine continuous_const.mul (Continuous.log ?_ hne)
  have := T.cont j
  unfold ray
  fun_prop

def rootTest (a : ℝ) {x : Ω} (hx : x ∉ exceptional) (f : (B × Ω) →ᵇ ℝ≥0) :
    C(Times × B, ℝ≥0) := ⟨_, f.continuous.comp (T.cont_clear a hx)⟩

theorem varying_clear (a : ℝ) {x : Ω} (hx : x ∉ exceptional) (f : (B × Ω) →ᵇ ℝ≥0)
    {r : ℕ → ℝ} (hr : ∀ i, r i ∈ Irad) (hl : Tendsto r atTop (𝓝 1))
    {μ : ℕ → FiniteMeasure B} {ν : FiniteMeasure B} (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun i => ∫⁻ z, (f (T.cleared a (r i) (x,z)) : ℝ≥0∞) ∂(μ i : Measure B))
      atTop (𝓝 (∫⁻ z, (f (T.cleared a 1 (x,z)) : ℝ≥0∞) ∂(ν : Measure B))) := by
  let u : ℕ → Times := fun i => ⟨r i,(hr i).1,(hr i).2.le⟩
  let v : Times := ⟨1,zero_le_one,le_rfl⟩
  have hu : Tendsto u atTop (𝓝 v) := tendsto_subtype_rng.mpr hl
  let g := fun t => BoundedContinuousFunction.mkOfCompact ((T.rootTest a hx f).curry t)
  have hg : Tendsto (fun i => g (u i)) atTop (𝓝 (g v)) :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (((T.rootTest a hx f).curry.continuous.tendsto v).comp hu))
  have H := (ENNReal.continuous_coe.tendsto _).comp (CriticalLength.varying_test h hg)
  simp only [Function.comp_def,FiniteMeasure.testAgainstNN_coe_eq] at H
  exact H

end Probes
end DiskDet.TripleAction

end
end

/-! ## RootedShift -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootShift : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootShift : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootShift : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Removing the exact insertion at an arclength-biased root. -/
namespace Probes
variable (T : Probes)

theorem at_mark (a : ℝ) {r : ℝ} (hr : r ∈ Irad) (z : B)
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ENNReal.ofReal (approx a r z x) * F (T.cleared a r (x,z)) ∂Pstd) =
      ∫⁻ x, F (T.seen (x,z)) ∂Pstd := by
  let g := fun y => F (z,y)
  have hg : Measurable g := hf.comp measurable_prodMk_left
  have h := congrArg (fun μ => ∫⁻ y, g y ∂μ)
    (process_tilt (fun i => T.z i z) (fun i => T.inside i z) (ray_lt hr z) a)
  dsimp only at h
  rw [lintegral_map hg (measurable_pi_lambda _ fun _ => (obs_meas _).sub measurable_const),
    lintegral_map hg (measurable_pi_lambda _ fun _ => obs_meas _),
    lintegral_withDensity_eq_lintegral_mul _ (bias_meas a (ray r z))
      (g := fun x => g (fun j => obs (T.z j z) x - a/2 * K (T.z j z) (ray r z)))
      (hf.comp ((T.cleared_meas a r).comp measurable_prodMk_right))] at h
  simp only [Pi.mul_apply,ray_bias hr] at h
  exact h

theorem rooted_cutoff (a : ℝ) {r : ℝ} (hr : r ∈ Irad)
    {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ z, F (T.cleared a r (x,z)) ∂(cutoff a r hr x : Measure B) ∂Pstd) =
      ∫⁻ p, F (T.seen p) ∂(Pstd).prod mCircle := by
  let G := fun p : Ω × B => ENNReal.ofReal (approx a r p.2 p.1) * F (T.cleared a r p)
  have hg : Measurable G :=
    ((measurable_approx a r).comp measurable_swap).ennreal_ofReal.mul
      (hf.comp (T.cleared_meas a r))
  have H : (∫⁻ x, ∫⁻ z, G (x,z) ∂mCircle ∂Pstd) =
      ∫⁻ p, F (T.seen p) ∂(Pstd).prod mCircle := by
    rw [← lintegral_prod G hg.aemeasurable,lintegral_prod_symm G hg.aemeasurable,
      lintegral_prod_symm (fun p => F (T.seen p)) (hf.comp T.seen_meas).aemeasurable]
    exact lintegral_congr fun z => T.at_mark a hr z hf
  refine Eq.trans (lintegral_congr_ae ?_) H
  filter_upwards [regular_ae] with x hx
  change (∫⁻ z, F (T.cleared a r (x,z)) ∂mCircle.withDensity
    (fun z => ENNReal.ofReal (W a r x z))) = _
  rw [lintegral_withDensity_eq_lintegral_mul (g := fun z => F (T.cleared a r (x,z))) _ (W_continuous a hr x).measurable.ennreal_ofReal
      (hf.comp ((T.cleared_meas a r).comp measurable_prodMk_left))]
  apply lintegral_congr
  intro z
  simp only [G,Pi.mul_apply,W,radial,if_neg hx,time,approx]

theorem rooted_bound {a : ℝ} (ha : 0 < a) (hb : a < 2) (f : (B × Ω) →ᵇ ℝ≥0) :
    (∫⁻ p, (f p : ℝ≥0∞) ∂(rootJoint (sub_limit ha hb)).map (T.cleared a 1)) ≤
      ∫⁻ p, (f p : ℝ≥0∞) ∂((Pstd).prod mCircle).map T.seen := by
  have hf := f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map hf (T.cleared_meas a 1),lintegral_map hf T.seen_meas,
    root_joint_int (F := fun p => (f (T.cleared a 1 p) : ℝ≥0∞)) (sub_measurable_limit ha hb) (hf.comp (T.cleared_meas a 1))]
  have ht (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨k,hk,he⟩ := sub_converges ha hb radiusAt ht radius_limit id strictMono_id
  have h := lintegral_liminf_le (μ := Pstd) (fun i =>
    root_int_meas (F := fun p => (f (T.cleared a (radiusAt (k i)) p) : ℝ≥0∞)) (measurable_cutoff a (ht (k i))) (hf.comp (T.cleared_meas a (radiusAt (k i)))))
  refine le_trans ?_ (h.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae,he] with x hx hμ
    exact (T.varying_clear a hx f (fun i => ht (k i))
      (radius_limit.comp hk.tendsto_atTop) hμ).liminf_eq.ge
  · simp_rw [T.rooted_cutoff a _ hf]
    exact le_of_eq (liminf_const _)

end Probes
end DiskDet.TripleAction

end
end

/-! ## RootedChaos -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootChaos : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootChaos : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootChaos : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! The radial Palm formula for the limiting chaos and countably many
continuous observation locations, including locations depending on the root. -/
namespace Probes

theorem eq_prob_of_test_le {μ ν : Measure (B × Ω)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : (B × Ω) →ᵇ ℝ≥0,
      (∫⁻ p, (f p : ℝ≥0∞) ∂μ) ≤ ∫⁻ p, (f p : ℝ≥0∞) ∂ν) : μ = ν := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let c := nndist f 0
  have hc (p) : f p ≤ c := BoundedContinuousFunction.NNReal.upper_bound f p
  let g : (B × Ω) →ᵇ ℝ≥0 := ⟨⟨fun p => c - f p,continuous_const.sub f.continuous⟩,
    isBounded_range_iff.mp ((isCompact_Icc (a := 0) (b := c)).isBounded.subset
      (by rintro _ ⟨p,rfl⟩; exact ⟨zero_le _,tsub_le_self⟩))⟩
  have H (ρ : Measure (B × Ω)) [IsProbabilityMeasure ρ] :
      (∫⁻ p, (f p : ℝ≥0∞) ∂ρ) + (∫⁻ p, (g p : ℝ≥0∞) ∂ρ) = (c : ℝ≥0∞) := by
    rw [← lintegral_add_left f.continuous.measurable.coe_nnreal_ennreal]
    have he (p) : (f p : ℝ≥0∞) + (g p : ℝ≥0∞) = (c : ℝ≥0∞) := by
      rw [← ENNReal.coe_add,show g p = c - f p from rfl,add_tsub_cancel_of_le (hc p)]
    simp_rw [he]
    rw [lintegral_const,measure_univ,mul_one]
  refine le_antisymm (h f) ((ENNReal.add_le_add_iff_right (g.lintegral_lt_top_of_nnreal μ).ne).mp ?_)
  exact (add_le_add le_rfl (h g)).trans (by rw [H ν,H μ])

variable (T : Probes) {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem rooted_law :
    (rootJoint (sub_limit ha hb)).map (T.cleared a 1) = ((Pstd).prod mCircle).map T.seen := by
  haveI := root_probability ha hb
  haveI := Measure.isProbabilityMeasure_map (μ := rootJoint (sub_limit ha hb))
    (T.cleared_meas a 1).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := (Pstd).prod mCircle) T.seen_meas.aemeasurable
  exact eq_prob_of_test_le (T.rooted_bound ha hb)

theorem rooted_integral {F : B × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ z, F (T.cleared a 1 (x,z)) ∂(sub_limit ha hb x : Measure B) ∂Pstd) =
      ∫⁻ z, ∫⁻ x, F (T.seen (x,z)) ∂Pstd ∂mCircle := by
  have h := congrArg (fun μ => ∫⁻ p, F p ∂μ) (T.rooted_law ha hb)
  dsimp only at h
  rw [lintegral_map hf (T.cleared_meas a 1),lintegral_map hf T.seen_meas,
    root_joint_int (F := fun p => F (T.cleared a 1 p)) (sub_measurable_limit ha hb)
      (hf.comp (T.cleared_meas a 1)),
    lintegral_prod_symm (fun p => F (T.seen p)) (hf.comp T.seen_meas).aemeasurable] at h
  exact h

end Probes
end DiskDet.TripleAction

end
end

/-! ## PathDecay -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdPathDecay : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountPathDecay : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactPathDecay : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

theorem path_neg_bound (z : B) (j : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    (Pstd) {x | 2*c*j - C < -pathAt z x j} ≤
      ENNReal.ofReal (Real.exp (-c^2*j + c*C)) := by
  let A := {x | 2*c*j - C < -pathAt z x j}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (obs_meas _).neg
  have h := exp_three (pt_lt j z) (pt_lt j z) (pt_lt j z) (-c) 0 0 (-c*(2*c*j-C))
  rw [← lintegral_indicator_one hA]
  refine le_trans ?_ (h.le.trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [regular_ae] with x hx
    by_cases hh : x ∈ A
    · rw [indicator_of_mem hh]
      change 2*c*j-C < -obs (pt j z) x at hh
      rw [obs_eq hx (pt_lt _ _)] at hh
      simp only [Pi.one_apply,zero_mul,add_zero]
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr
        (by linarith [mul_le_mul_of_nonneg_left hh.le hc.le]))
    · rw [indicator_of_notMem hh]; exact zero_le _
  · rw [pt_diag]
    apply le_of_eq
    congr 2
    ring

theorem path_neg_small (z : B) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᵐ x ∂Pstd, ∀ᶠ j : ℕ in atTop, -pathAt z x j ≤ 2*c*j - C := by
  have hs : Summable (fun j : ℕ => Real.exp (-c^2*j + c*C)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-c^2)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hc)))
    simpa only [Real.exp_add,mul_comm (-c^2),Real.exp_nat_mul] using
      h.mul_right (Real.exp (c*C))
  have h := ae_eventually_notMem (μ := Pstd) (s := fun j : ℕ =>
    {x | 2*c*j - C < -pathAt z x j}) (ne_top_of_le_ne_top
      hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => path_neg_bound z j hc C))
  simpa only [mem_setOf_eq,not_lt] using h

theorem at_fixed_point (z : B) :
    ∀ᵐ x ∂Pstd, Tendsto (fun j => pathAt z x j / (j:ℝ)) atTop (𝓝 0) := by
  let c := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hc (n) : 0 < c n := by unfold c; positivity
  filter_upwards [ae_all_iff.mpr (fun n => path_small z (hc n) 0),
    ae_all_iff.mpr (fun n => path_neg_small z (hc n) 0)] with x hx hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hε))).exists
  change c n < ε/2 at hn
  filter_upwards [hx n,hy n,eventually_gt_atTop (0:ℕ)] with j hu hl hj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hj',div_lt_iff₀ hj',abs_lt]
  constructor <;> nlinarith

theorem root_lower (j : ℕ) (z : B) : 2*(j:ℝ) ≤ K (pt j z) (ray 1 z) := by
  rw [K,pt,ray,chord,mul_one,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    norm_mul,z.property,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (r_lt j))]
  have h : 1-radiusAt j ≤ Real.exp (-(j:ℝ)) := by
    rw [← r_time]
    nlinarith [r_nonneg j,r_lt j]
  have e := Real.log_le_log (sub_pos.mpr (r_lt j)) h
  rw [Real.log_exp] at e
  linarith

theorem root_drift (z : B) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j => (a/2 * K (pt j z) (ray 1 z)) / (j:ℝ)) atTop (𝓝 a) := by
  have he : Tendsto (fun j : ℕ => a + 2*a * (j:ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (2*a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    exact (le_div_iff₀ hj').mpr (by nlinarith [mul_le_mul_of_nonneg_left (root_lower j z) ha.le])
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    rw [div_le_iff₀ hj',add_mul,mul_assoc (2*a),inv_mul_cancel₀ hj'.ne']
    nlinarith [mul_le_mul_of_nonneg_left (ray_time (r := 1) ⟨zero_le_one,le_rfl⟩ j z z) ha.le]

end DiskDet.TripleAction

end
end

/-! ## RootedThickness -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdThickPath : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountThickPath : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactThickPath : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Observations along a rooted ray and along measurable choices of nearby rays. -/
theorem Probes.rooted_ae (T : Probes) {a : ℝ} (ha : 0 < a) (hb : a < 2)
    {p : B × Ω → Prop} (hm : MeasurableSet {y | p y})
    (h : ∀ z, ∀ᵐ x ∂Pstd, p (T.seen (x,z))) :
    ∀ᵐ x ∂Pstd, ∀ᵐ z ∂(sub_limit ha hb x : Measure B), p (T.cleared a 1 (x,z)) := by
  have hp : ∀ᵐ q ∂((Pstd).prod mCircle).map T.seen, p q :=
    (ae_map_iff T.seen_meas.aemeasurable hm).mpr <|
      (Measure.ae_prod_iff_ae_ae (T.seen_meas hm)).mpr <|
        (Measure.ae_ae_comm (p := fun x z => p (T.seen (x,z))) (T.seen_meas hm)).mpr
          (ae_of_all _ h)
  rw [← T.rooted_law ha hb] at hp
  have hh := Measure.ae_ae_of_ae_bind
    (root_kernel_meas (sub_measurable_limit ha hb)).aemeasurable
    (ae_of_ae_map (T.cleared_meas a 1).aemeasurable hp)
  exact hh.mono fun _ hx => ae_of_ae_map measurable_prodMk_left.aemeasurable hx

def rays : Probes := ⟨pt,fun j => by unfold pt; fun_prop,pt_lt⟩

theorem thick_points {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, ∀ᵐ z ∂(sub_limit ha hb x : Measure B),
      Tendsto (fun j => pathAt z x j / (j:ℝ)) atTop (𝓝 a) := by
  let p := fun y : B × Ω => Tendsto (fun j => y.2 j / (j:ℝ)) atTop (𝓝 0)
  have hmeas (j : ℕ) : Measurable (fun y : B × Ω => y.2 j / (j:ℝ)) := by fun_prop
  have hm : MeasurableSet {y | p y} := measurableSet_tendsto (𝓝 0) hmeas
  filter_upwards [rays.rooted_ae ha hb hm at_fixed_point] with x hx
  filter_upwards [hx] with z hz
  have h := hz.add (root_drift z ha)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  change (pathAt z x j - a/2 * K (pt j z) (ray 1 z)) / (j:ℝ) + _ = _
  rw [sub_div,sub_add_cancel]

theorem inserted_thick {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂sub_tilt ha hb, ∀ᵐ z ∂sub_inserted ha hb x,
      Tendsto (fun j => pathAt z x j / (j:ℝ)) atTop (𝓝 a) := by
  rw [sub_tilt_equivalent ha hb]
  exact (thick_points ha hb).mono fun _ hx => (withDensity_absolutelyContinuous _ _).ae_le hx

theorem moving_neg (z : ℕ → B) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᵐ x ∂Pstd, ∀ᶠ j : ℕ in atTop, -pathAt (z j) x j ≤ 2*c*j - C := by
  have hs : Summable (fun j : ℕ => Real.exp (-c^2*j + c*C)) := by
    have h := summable_geometric_of_lt_one (Real.exp_pos (-c^2)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sq_pos_of_pos hc)))
    simpa only [Real.exp_add,mul_comm (-c^2),Real.exp_nat_mul] using
      h.mul_right (Real.exp (c*C))
  have h := ae_eventually_notMem (μ := Pstd) (s := fun j : ℕ =>
    {x | 2*c*j - C < -pathAt (z j) x j}) (ne_top_of_le_ne_top
      hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun j => path_neg_bound (z j) j hc C))
  simpa only [mem_setOf_eq,not_lt] using h


end DiskDet.TripleAction

end
end

/-! ## RootCancellation -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootCancel : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootCancel : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootCancel : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Cancel the boundary insertion by a continuous multiplier even at the root. -/
local instance rootB : Nonempty B := ⟨unitMark⟩
def allRays : Probes where
  z i _ := pt i.unpair.1 (denseSeq B i.unpair.2)
  cont _ := continuous_const
  inside _ _ := pt_lt _ _

variable {a : ℝ}

def eraseFactor (ha : 0 < a) (w : B) : C(ℝ × B, ℝ≥0) :=
  ⟨fun p => (‖p.2.val - (p.1:ℂ)*w.val‖ ^ (a^2/2)).toNNReal, by
    apply continuous_real_toNNReal.comp
    exact (show Continuous (fun p : ℝ × B => ‖p.2.val - (p.1:ℂ)*w.val‖) by fun_prop).rpow_const
      fun _ => Or.inr (by positivity)⟩

def eraseTest (ha : 0 < a) (w : B) (r : ℝ) : B →ᵇ ℝ≥0 :=
  .mkOfCompact ((eraseFactor ha w).curry r)

variable (ha : 0 < a)

theorem erase_at (w z : B) (r : ℝ) (hne : 0 < ‖z.val - (r:ℂ)*w.val‖) :
    (eraseTest ha w r z : ℝ) = Real.exp (a^2/2 * Real.log ‖z.val - (r:ℂ)*w.val‖) := by
  change (((‖z.val - (r:ℂ)*w.val‖ ^ (a^2/2)).toNNReal : ℝ≥0) : ℝ) = _
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hne.le _),Real.rpow_def_of_pos hne,mul_comm]

theorem erase_shift {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w)) (n : ℕ) (z : B) :
    W a (radiusAt n) y z = W a (radiusAt n) x z * (eraseTest ha w (radiusAt n) z : ℝ) := by
  have hr : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  have hK : Continuous (fun p => K (ray (radiusAt n) p) (ray 1 w)) := by
    have hne (p : B) : ‖1 - ray (radiusAt n) p * conj (ray 1 w)‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro e
      have hh := congrArg norm e
      rw [norm_one,norm_mul,Complex.norm_conj,ray,ray,radial_norm hr.1,
        radial_norm zero_le_one,mul_one] at hh
      exact hr.2.ne hh.symm
    unfold K
    refine continuous_const.mul (Continuous.log ?_ hne)
    unfold ray
    fun_prop
  have hh : obs (ray (radiusAt n) z) x - a/2 * K (ray (radiusAt n) z) (ray 1 w) =
      obs (ray (radiusAt n) z) y := by
    refine congrFun ((denseRange_denseSeq B).equalizer
      ((obs_ray_cont hr hx).sub ((continuous_const (y := a/2)).mul hK)) (obs_ray_cont hr hy) ?_) z
    funext k
    simpa only [Probes.cleared,Probes.seen,allRays,Nat.unpair_pair,Function.comp_apply,
      Pi.sub_apply,Pi.mul_apply,pt,ray] using congrFun (congrArg Prod.snd he) (Nat.pair n k)
  have h := palm_density a 1 (radiusAt n) z w x y hh
  rw [one_mul] at h
  have hn := norm_sub_norm_le z.val ((radiusAt n:ℂ)*w.val)
  rw [z.property,radial_norm hr.1] at hn
  rw [erase_at ha w z _ ((sub_pos.mpr hr.2).trans_le hn)]
  change approx a (radiusAt n) z x = _ at h
  have heq : W a (radiusAt n) x z = approx a (radiusAt n) z x := by
    simp only [W,radial,if_neg hx,time,approx]
  have heq' : W a (radiusAt n) y z = approx a (radiusAt n) z y := by
    simp only [W,radial,if_neg hy,time,approx]
  rw [heq,heq',h,kernel,mul_comm (Real.exp _ * _),← mul_assoc,← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

theorem erase_cutoff {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w)) (n : ℕ) (hr : radiusAt n ∈ Irad)
    (f : B →ᵇ ℝ≥0) :
    (cutoff a (radiusAt n) hr y).testAgainstNN f =
      (cutoff a (radiusAt n) hr x).testAgainstNN (eraseTest ha w (radiusAt n) * f) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.testAgainstNN_coe_eq,FiniteMeasure.testAgainstNN_coe_eq]
  have hc (y : Ω) : (cutoff a (radiusAt n) hr y : Measure B) =
      mCircle.withDensity (fun z => ENNReal.ofReal (W a (radiusAt n) y z)) := rfl
  simp_rw [hc]
  rw [lintegral_withDensity_eq_lintegral_mul _
      (W_continuous a hr _).measurable.ennreal_ofReal f.continuous.measurable.coe_nnreal_ennreal,
    lintegral_withDensity_eq_lintegral_mul _ (W_continuous a hr _).measurable.ennreal_ofReal
      (eraseTest ha w (radiusAt n) * f).continuous.measurable.coe_nnreal_ennreal]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply, Pi.mul_apply,erase_shift ha hx hy w he n,ENNReal.ofReal_mul (W_pos _ _ _ _).le,
    ENNReal.ofReal_coe_nnreal,BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,mul_assoc]

def recover (a : ℝ) (k : ℕ → ℕ) (x : Ω) (μ : FiniteMeasure B) :=
  Tendsto (fun i => cutoff a (radiusAt (k i)) ⟨r_nonneg _,r_lt _⟩ x) atTop (𝓝 μ)

theorem erase_limit {x y : Ω} (hx : x ∉ exceptional) (hy : y ∉ exceptional) (w : B)
    (he : allRays.cleared a 1 (x,w) = allRays.seen (y,w))
    {k : ℕ → ℕ} (hk : StrictMono k) {μ ν : FiniteMeasure B}
    (hμ : recover a k x μ) (hν : recover a k y ν) :
    (ν : Measure B) = (μ : Measure B).withDensity (fun z => (eraseTest ha w 1 z : ℝ≥0∞)) := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have h₁ := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hν f
  have hmul : Tendsto (fun i => eraseTest ha w (radiusAt (k i)) * f) atTop
      (𝓝 (eraseTest ha w 1 * f)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have hF := ((eraseFactor ha w).curry.continuous.tendsto 1).comp
      (radius_limit.comp hk.tendsto_atTop)
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hF.mul (tendsto_const_nhds (x := f.toContinuousMap)))
  have h₂ := CriticalLength.varying_test hμ hmul
  have h := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (erase_cutoff ha hx hy w he (k i) ⟨r_nonneg _,r_lt _⟩ f).symm))
  rw [← FiniteMeasure.testAgainstNN_coe_eq,h,FiniteMeasure.testAgainstNN_coe_eq,
    lintegral_withDensity_eq_lintegral_mul _ (eraseTest ha w 1).continuous.measurable.coe_nnreal_ennreal
      f.continuous.measurable.coe_nnreal_ennreal]
  exact lintegral_congr fun z => by
    rw [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply]

end DiskDet.TripleAction

end
end

/-! ## FixedPotential -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdFixedEnergy : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountFixedEnergy : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactFixedEnergy : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! Integrability of a power singularity at a fixed point up to
the typical unrooted local dimension, strictly below the endpoint. -/
open Real

def extra (a u : ℝ) := (1+a^2/4-u^2/2)/3

theorem extra_pos {a u : ℝ} (hh : u^2/2 < 1+a^2/4) : 0 < extra a u := by
  unfold extra
  linarith

def extraTerm (a u : ℝ) (w : B) (j : ℕ) (x : Ω) (μ : Measure B) :=
  ENNReal.ofReal (exp ((u^2/2 + extra a u)*j)) * (compensate a w j x * μ (cap j w))

variable {a : ℝ} (ha : 0 < a) (hb : a < 2) {u : ℝ} (hh : u^2/2 < 1+a^2/4)


theorem extra_mean (w : B) (j : ℕ) :
    (∫⁻ x, extraTerm a u w j x (sub_limit ha hb x : Measure B) ∂Pstd) ≤
      ENNReal.ofReal (exp (-extra a u*j + a^2)) * cost (Real.sqrt (2*(1-extra a u))) w := by
  let b := Real.sqrt (2*(1-extra a u))
  have h : b^2 = 2*(1-extra a u) := Real.sq_sqrt (by unfold extra; nlinarith [sq_nonneg u])
  unfold extraTerm
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_left' (chaos_price ha hb j w) _)
    (le_trans ?_ (mul_le_mul_left' (cap_price b w j) _))
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,← Real.exp_add,h]
  exact le_of_eq (by congr 3; unfold extra; ring)

include hh
theorem extra_finite (w : B) :
    ∀ᵐ x ∂Pstd, (∑' j, extraTerm a u w j x (sub_limit ha hb x : Measure B)) ≠ ∞ := by
  let b := Real.sqrt (2*(1-extra a u))
  have h : b^2 = 2*(1-extra a u) := Real.sq_sqrt (by unfold extra; nlinarith [sq_nonneg u])
  have hc : cost b w ≠ ∞ := cost_finite (by rw [h];linarith [extra_pos hh]) w
  have hs : Summable (fun n : ℕ => exp (-extra a u*n + a^2)) := by
    have hg := summable_geometric_of_lt_one (exp_pos (-extra a u)).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos (extra_pos hh)))
    simpa only [Real.exp_add,mul_comm (-extra a u),Real.exp_nat_mul] using hg.mul_right (exp (a^2))
  have hm (j : ℕ) : Measurable (fun x => extraTerm a u w j x (sub_limit ha hb x : Measure B)) :=
    measurable_const.mul ((comp_meas _ _ _).mul
      ((Measure.measurable_coe (cap_meas j w)).comp (sub_limit_meas ha hb)))
  have ht : (∫⁻ x, ∑' j, extraTerm a u w j x (sub_limit ha hb x : Measure B) ∂Pstd) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun j => extra_mean ha hb w j))
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs.tsum_ofReal_ne_top hc
  exact (ae_lt_top (Measurable.ennreal_tsum hm) ht).mono fun _ hx => hx.ne

theorem extra_series (w : B) :
    ∀ᵐ x ∂Pstd, ballSeries u w (sub_limit ha hb x : Measure B) ≠ ∞ := by
  filter_upwards [extra_finite ha hb hh w, path_small w
    (div_pos (extra_pos hh) ha) 0] with x hx he
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let f := fun j : ℕ => a/2*obs (pt j w) x - extra a u*j
  let C := ∑ j ∈ Finset.range k, |f j|
  have hC (j : ℕ) : f j ≤ C := by
    by_cases h : j < k
    · exact (le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr h))
    have he' := mul_le_mul_of_nonneg_left (hk j (le_of_not_gt h)) ha.le
    unfold pathAt at he'
    have hh : a * (extra a u/a) = extra a u := by field_simp
    have hf : f j ≤ 0 := by
      unfold f
      linarith [congrArg (fun y : ℝ => y*j) hh]
    exact hf.trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := exp C)) hx) ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold extraTerm compensate
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (exp_pos _).le),← exp_add,← exp_add]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have h := hC j
  unfold f at h
  linarith

theorem extra_potential (w : B) :
    ∀ᵐ x ∂Pstd, Integrable (fun z => kernel u 1 (w,z)) (sub_limit ha hb x : Measure B) := by
  filter_upwards [extra_series ha hb hh w] with x hx
  let μ : Measure B := sub_limit ha hb x
  have hm : Measurable (fun z => kernel u 1 (w,z)) :=
    (measurable_kernel u 1).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h (z : B) : ‖kernel u 1 (w,z)‖ₑ = ENNReal.ofReal (kernel u 1 (w,z)) :=
    Real.enorm_of_nonneg (exp_pos _).le
  simp_rw [h]
  refine lt_of_le_of_lt (lintegral_mono (spike_bound u w)) ?_
  have hf (j : ℕ) : Measurable (spike u w j) :=
    measurable_const.indicator (cap_meas j w)
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum (fun j => (hf j).aemeasurable)]
  have he (j : ℕ) : (∫⁻ z, spike u w j z ∂μ) =
      ENNReal.ofReal (exp (u^2/2*j)) * μ (cap j w) := by
    unfold spike
    rw [lintegral_indicator (cap_meas j w),setLIntegral_const]
  change μ univ + _ * (∑' j, ∫⁻ z, spike u w j z ∂μ) < ∞
  simp_rw [he]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,(ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx).lt_top⟩

end DiskDet.TripleAction


end
end

/-! ## RootPotential -/
section
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open HarmonicMass HarmonicKernel UniformEmbedding RadialPairMoment RadialMeasure
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance probStdRootPotential : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
local instance bCountRootPotential : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

open scoped BoundedContinuousFunction
local instance compactRootPotential : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

/-! At a chaos-typical center the potential of order d is finite
for all fixed orders below 1 - a²/4. -/

def rieszValue (b : ℝ) (w : B) (μ : Measure B) :=
  ∫⁻ z, ENNReal.ofReal (kernel b 1 (w,z)) ∂μ

theorem potential_meas (b : ℝ) {X : Type*} [MeasurableSpace X] {M : X → FiniteMeasure B}
    (hM : Measurable M) {W : X → B} (hW : Measurable W) :
    Measurable (fun x => rieszValue b (W x) (M x : Measure B)) := by
  let κ : Kernel X B := ⟨fun x => M x,measurable_subtype_coe.comp hM⟩
  have hm : Measurable (fun x => (M x : Measure B).map (Prod.mk x)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs (fun x => (M x).property)
  have hf : Measurable (fun p : X × B => ENNReal.ofReal (kernel b 1 (W p.1,p.2))) :=
    ((measurable_kernel b 1).comp ((hW.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  simpa only [rieszValue,Function.comp_def,lintegral_map hf measurable_prodMk_left] using
    (Measure.measurable_lintegral hf).comp hm

theorem potential_cancel {a b u : ℝ} (ha : 0 < a) (h : u^2 = a^2 + b^2) (w : B)
    (μ : Measure B) [NoAtoms μ] :
    rieszValue u w (μ.withDensity (fun z => (eraseTest ha w 1 z : ℝ≥0∞))) =
      rieszValue b w μ := by
  unfold rieszValue
  have hm : Measurable (fun z => ENNReal.ofReal (kernel u 1 (w,z))) :=
    ((measurable_kernel u 1).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ (eraseTest ha w 1).continuous.measurable.coe_nnreal_ennreal hm]
  apply lintegral_congr_ae
  have hw : ∀ᵐ z ∂μ, z ≠ w := by simp [ae_iff]
  filter_upwards [hw] with z hz
  have hn : 0 < ‖z.val - ((1:ℝ):ℂ)*w.val‖ := by
    simpa using norm_sub_pos_iff.mpr (mt Subtype.ext hz)
  rw [Pi.mul_apply,← ENNReal.ofReal_coe_nnreal,erase_at ha w z 1 hn,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,kernel,kernel,← Real.exp_add,h]
  congr 2
  ring

theorem rooted_potential {a b : ℝ} (ha : 0 < a) (hb : a < 2)
    (hd : b^2/2 < 1-a^2/4) :
    ∀ᵐ x ∂Pstd, ∀ᵐ w ∂(sub_limit ha hb x : Measure B),
      rieszValue b w (sub_limit ha hb x : Measure B) ≠ ∞ := by
  let u := Real.sqrt (a^2 + b^2)
  have hu : u^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hh : u^2/2 < 1+a^2/4 := by linarith
  have ht (n) : radiusAt n ∈ Irad := ⟨r_nonneg n,r_lt n⟩
  obtain ⟨k,hk,hconv⟩ := sub_converges ha hb radiusAt ht radius_limit id strictMono_id
  let M := sub_limit ha hb
  let good := fun x => x ∉ exceptional ∧ recover a k x (M x) ∧ NoAtoms (M x : Measure B)
  have hg : ∀ᵐ x ∂Pstd, good x := regular_ae.and (hconv.and (sub_atomless ha hb))
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hG (x) (hx : x ∉ N) : good x := by_contra fun h => hx (hN h)
  have hN' := measure_eq_zero_iff_ae_notMem.mp hz
  let S := fun v => {p : Ω × B | rieszValue v p.2 (M p.1 : Measure B) ≠ ∞}
  have hS (v) : MeasurableSet (S v) := ((potential_meas v ((sub_measurable_limit ha hb).comp measurable_fst) measurable_snd)
      (measurableSet_singleton ∞)).compl
  let A := {p : Ω × B | p.1 ∉ N}
  have hA : MeasurableSet A := measurable_fst hm.compl
  have hdj : Disjoint (allRays.seen '' (A ∩ S u))
      (allRays.cleared a 1 '' (A ∩ (S b)ᶜ)) := by
    rw [disjoint_left]
    rintro _ ⟨⟨y,w⟩,⟨hy,hu'⟩,rfl⟩ ⟨⟨x,z⟩,⟨hx,hb'⟩,he⟩
    have hw : z = w := congrArg Prod.fst he
    subst z
    obtain ⟨hxr,hxc,hxn⟩ := hG x hx
    obtain ⟨hyr,hyc,_⟩ := hG y hy
    have hi : rieszValue u w (M y : Measure B) ≠ ∞ := hu'
    rw [erase_limit ha hxr hyr w he hk hxc hyc,potential_cancel ha hu] at hi
    exact hb' hi
  obtain ⟨U,hU,hD,hmeas⟩ := ((hA.inter (hS u)).analyticSet_image allRays.seen_meas).measurablySeparable
    ((hA.inter (hS b).compl).analyticSet_image (allRays.cleared_meas a 1)) hdj
  have hseen (z : B) : ∀ᵐ x ∂Pstd, allRays.seen (x,z) ∈ U := by
    filter_upwards [hN',extra_potential ha hb hh z] with x hx hi
    exact hU ⟨(x,z),⟨hx,hi.lintegral_lt_top.ne⟩,rfl⟩
  filter_upwards [hN',allRays.rooted_ae ha hb (p := fun y => y ∈ U) hmeas hseen] with x hx he
  filter_upwards [he] with w hw
  by_contra hbad
  exact disjoint_left.mp hD ⟨(x,w),⟨hx,fun h => h hbad⟩,rfl⟩ hw

end DiskDet.TripleAction

end
end
