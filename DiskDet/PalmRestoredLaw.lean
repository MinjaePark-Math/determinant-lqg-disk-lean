import DiskDet.MarkedRadialTranslation
import DiskDet.RootPotential
import DiskDet.SubcriticalRecovery

/-! ## SubcriticalRadialLaw -/
section
/-!
Finite-mode identities for the three-mark radial measure throughout 0 < a < 2.
The shift is first passed through the weak limit against bounded tests.
Only then is the singular insertion applied. The disk identification remains separate.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DiskDet.SubcriticalRadial
open TripleAction (sub_limit sub_converges sub_inserted sub_inserted_measurable sub_finite_positive
  sub_perimeter_moment sub_tilt sub_bias sub_normalizer markedMass)
open MarkedRadial (center_meas center_ae center_law left_inverse mulTest multiplier tilted_test
  jac jac_eq toSphere sphere_meas)
open ModeChange ModeChange.TranslationTail ModeChange.Subcritical HarmonicMass
open RadialMeasure RadialPairMoment
local notation "Pstd" => Loops.coordinateLaw 1
local notation "B" => UniformEmbedding.Boundary
local notation "Ω" => (ℕ → ℝ)
local notation "I" => Set.Ico (0 : ℝ) 1
set_option maxHeartbeats 600000
variable {a q r : ℝ} {ζ : ℂ}

local instance : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1

local instance : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology

theorem test_limit (ha : 0 < a) (hb : a < 2) (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3)
    (n : ℕ) (u : Ω) :
    ∀ᵐ x ∂Subcritical.base q a, ∀ f : B →ᵇ ℝ≥0,
      (sub_limit ha hb (MarkedRadial.center q a (shift n u x))).testAgainstNN f =
        (sub_limit ha hb (MarkedRadial.center q a x)).testAgainstNN (mulTest q a n u 1 * f) := by
  obtain ⟨v,hv,hl⟩ := radii_exist
  obtain ⟨s,hs,h⟩ := sub_converges ha hb v hv hl id strictMono_id
  have hh := center_ae (a := a) hq (regular_ae.and h)
  have hh' : ∀ᵐ x ∂(Subcritical.base q a).map (shift n u), MarkedRadial.center q a x ∉ exceptional ∧
      Tendsto (fun i => cutoff a (v (s i)) (hv (s i)) (MarkedRadial.center q a x))
        atTop (𝓝 (sub_limit ha hb (MarkedRadial.center q a x))) := by
    rw [gaussian_translation hq hζ]
    exact (withDensity_absolutelyContinuous _ _).ae_le hh
  filter_upwards [hh,ae_of_ae_map (measurable_shift n u).aemeasurable hh'] with x hx hy f
  have h₁ := FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp hy.2 f
  have hmul : Tendsto (fun i => mulTest q a n u (v (s i)) * f) atTop
      (𝓝 (mulTest q a n u 1 * f)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have hF := ((multiplier q a n u).curry.continuous.tendsto 1).comp (hl.comp hs.tendsto_atTop)
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (hF.mul (tendsto_const_nhds (x := f.toContinuousMap)))
  have h₂ := CriticalLength.varying_test hx.2 hmul
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i =>
    (tilted_test n u x hx.1 hy.1 (hv (s i)) f).symm))

theorem covariance (ha : 0 < a) (hb : a < 2) (hq : 0 < q) (hζ : IsPrimitiveRoot ζ 3) (n : ℕ) (u : Ω) :
    ∀ᵐ x ∂Subcritical.base q a, sub_inserted ha hb (MarkedRadial.center q a (shift n u x)) =
      (sub_inserted ha hb (MarkedRadial.center q a x)).withDensity (jac q a n u) := by
  filter_upwards [test_limit ha hb hq hζ n u] with x hx
  have hm : Measurable (jac q a n u) := by
    simp_rw [show jac q a n u = fun z => (mulTest q a n u 1 z : ℝ≥0∞) from funext (jac_eq _ _ _ _)]
    exact (mulTest q a n u 1).continuous.measurable.coe_nnreal_ennreal
  let μ : Measure B := sub_limit ha hb (MarkedRadial.center q a x)
  have he : (sub_limit ha hb (MarkedRadial.center q a (shift n u x)) : Measure B) =
      μ.withDensity (jac q a n u) := by
    haveI : IsFiniteMeasure (μ.withDensity (jac q a n u)) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      simp_rw [jac_eq]
      exact (mulTest q a n u 1).lintegral_lt_top_of_nnreal μ
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    rw [← FiniteMeasure.testAgainstNN_coe_eq,hx,FiniteMeasure.testAgainstNN_coe_eq,
      lintegral_withDensity_eq_lintegral_mul _ hm f.continuous.measurable.coe_nnreal_ennreal]
    apply lintegral_congr
    intro z
    rw [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply,jac_eq]
  unfold sub_inserted
  rw [he,← withDensity_mul _ hm (measurable_insertion a).ennreal_ofReal,
    ← withDensity_mul _ (measurable_insertion a).ennreal_ofReal hm]
  rw [mul_comm (jac q a n u)]

def rawKernel (q : ℝ) (ha : 0 < a) (hb : a < 2) : Kernel Ω TranslationTail.Boundary :=
  ⟨fun x => (sub_inserted ha hb (MarkedRadial.center q a x)).map toSphere, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.map_apply sphere_meas hs]
    exact (Measure.measurable_coe (sphere_meas hs)).comp
      ((sub_inserted_measurable ha hb).comp (center_meas q a))⟩

theorem kernel_total (q : ℝ) (ha : 0 < a) (hb : a < 2) (x : Ω) :
    rawKernel q ha hb x Set.univ = sub_inserted ha hb (MarkedRadial.center q a x) Set.univ := by
  change ((sub_inserted ha hb (MarkedRadial.center q a x)).map toSphere) Set.univ = _
  rw [Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]

theorem kernel_good (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Subcritical.base q a, x ∈ KernelLength.good (rawKernel q ha hb) := by
  filter_upwards [center_ae (a := a) hq (sub_finite_positive ha hb)] with x hx
  change rawKernel q ha hb x Set.univ ≠ 0 ∧ rawKernel q ha hb x Set.univ ≠ ⊤
  rw [kernel_total]
  exact ⟨hx.1.ne',hx.2.1.ne⟩

theorem kernel_moment (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    Integrable (fun x => (rawKernel q ha hb x Set.univ).toReal ^ (4/a^2-2))
      (Subcritical.base q a) := by
  have hi := (sub_perimeter_moment ha hb).1
  rw [← center_law hq a] at hi
  simp_rw [kernel_total]
  exact hi.comp_measurable (center_meas q a)

/-- The probability and finite polynomial translation formula for the radial
three-mark measure with the paper's exponent and shifted coordinates. -/
theorem radial_translation (hq : 0 < q) (ha : 0 < a) (hb : a < 2)
    (hζ : IsPrimitiveRoot ζ 3) :
    let P := (KernelLength.data (rawKernel q ha hb)).law q a (4/a^2-2)
    IsProbabilityMeasure P ∧ Formula P ζ q (speed q a) (4/a^2-2) := by
  apply KernelLength.subcritical_translation _ hq hζ (kernel_good hq ha hb) _ (kernel_moment hq ha hb)
  intro n u
  filter_upwards [covariance ha hb hq hζ n u] with x hx
  change (sub_inserted ha hb (MarkedRadial.center q a (shift n u x))).map toSphere =
    ((sub_inserted ha hb (MarkedRadial.center q a x)).map toSphere).withDensity _
  have hm : Measurable (fun z : TranslationTail.Boundary =>
      ENNReal.ofReal (Real.exp (speed q a * poly n u z.val))) := by
    have := continuous_poly n u
    fun_prop
  rw [hx,SequenceLaw.map_density_comp _ sphere_meas hm]
  rfl

theorem harmonic_tail (hq : 0 < q) (ha : 0 < a) (hb : a < 2)
    (hζ : IsPrimitiveRoot ζ 3) (M : ℕ) :
    let P := (KernelLength.data (rawKernel q ha hb)).law q a (4/a^2-2)
    let H := fun w => ∑' j, coeff j w • planeMode j
    (∀ᵐ w ∂P, HasSum (fun j => coeff j w • planeMode j) (H w)) ∧
    Integrable (fun w => ‖H w - ∑ j ∈ Finset.range (2*M), coeff j w • planeMode j‖ ^ 2) P ∧
    ∀ᵐ w ∂P,
      P[fun v => ‖H v - ∑ j ∈ Finset.range (2*M), coeff j v • planeMode j‖ ^ 2 |
          MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
        4 * Real.pi * Real.exp (momentCost q (speed q a) (4/a^2-2)) / (M + 1) := by
  obtain ⟨hP,hF⟩ := radial_translation hq ha hb hζ
  exact hF.conditional_tail (hζ.norm'_eq_one (by decide)) hq (by unfold speed; positivity) M

def sampleState (q : ℝ) (ha : 0 < a) (hb : a < 2) : Ω → TranslationTail.State :=
  (KernelLength.data (rawKernel q ha hb)).state ∘ affine q a

theorem sampleState_meas (q : ℝ) (ha : 0 < a) (hb : a < 2) : Measurable (sampleState q ha hb) :=
  (KernelLength.data (rawKernel q ha hb)).measurable_state.comp (measurable_affine q a)

theorem fixed_sample (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, KernelLength.fixed (rawKernel q ha hb) (affine q a x) =
      (sub_inserted ha hb x).map toSphere := by
  have h := kernel_good hq ha hb
  rw [← standard_to_base] at h
  filter_upwards [ae_of_ae_map (measurable_affine _ _).aemeasurable h] with x hx
  rw [KernelLength.fixed,if_pos hx]
  change (sub_inserted ha hb (MarkedRadial.center q a (affine q a x))).map toSphere = _
  rw [left_inverse hq]

theorem mass_sample (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂Pstd, (KernelLength.data (rawKernel q ha hb)).mass (affine q a x) =
      markedMass ha hb x := by
  filter_upwards [fixed_sample hq ha hb] with x hx
  change (KernelLength.fixed (rawKernel q ha hb) (affine q a x) Set.univ).toReal = _
  rw [hx,Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]
  rfl

theorem sample_length (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    ∀ᵐ x ∂sub_tilt ha hb, (sampleState q ha hb x).1 = affine q a x ∧
      TranslationTail.length (sampleState q ha hb x) =
        (DiskDet.Boundary.unitPerimeter (sub_inserted ha hb x)).map toSphere := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [fixed_sample hq ha hb] with x hx
  refine ⟨rfl,?_⟩
  change (KernelLength.fixed (rawKernel q ha hb) (affine q a x) Set.univ)⁻¹ •
    KernelLength.fixed (rawKernel q ha hb) (affine q a x) = _
  rw [hx,Measure.map_apply sphere_meas MeasurableSet.univ,Set.preimage_univ]
  ext s hs
  rw [Measure.smul_apply,Measure.map_apply sphere_meas hs,Measure.map_apply sphere_meas hs,
    DiskDet.Boundary.unitPerimeter,Measure.smul_apply]

theorem law_eq (hq : 0 < q) (ha : 0 < a) (hb : a < 2) :
    (KernelLength.data (rawKernel q ha hb)).law q a (4/a^2-2) =
      (sub_tilt ha hb).map (sampleState q ha hb) := by
  let d := KernelLength.data (rawKernel q ha hb)
  have hz : d.partition q a (4/a^2-2) =
      ∫⁻ x, (((markedMass ha hb x).toNNReal ^ (4/a^2-2) : ℝ≥0) : ℝ≥0∞) ∂Pstd := by
    rw [partition_from_standard,sub_normalizer ha hb,
      ofReal_integral_eq_lintegral_ofReal (sub_perimeter_moment ha hb).1
        (ae_of_all _ fun x => Real.rpow_nonneg
          (show 0 ≤ markedMass ha hb x from ENNReal.toReal_nonneg) _)]
    apply lintegral_congr_ae
    filter_upwards [mass_sample hq ha hb] with x hx
    unfold d
    rw [hx]
  rw [law_from_standard]
  have hw : (d.bias (4/a^2-2) (d.partition q a (4/a^2-2)) ∘ affine q a) =ᵐ[Pstd]
      sub_bias ha hb := by
    filter_upwards [mass_sample hq ha hb] with x hx
    rw [Function.comp_apply,Raw.bias,hz,sub_bias,DiskDet.Boundary.perimeterBias,
      DiskDet.Boundary.normalize]
    simp only [div_eq_mul_inv]
    change d.mass (affine q a x) = _ at hx
    rw [hx,ENNReal.ofReal,Real.toNNReal_rpow_of_nonneg
      (show 0 ≤ markedMass ha hb x from ENNReal.toReal_nonneg)]
  exact congrArg (fun μ : Measure Ω => μ.map (sampleState q ha hb)) (withDensity_congr_ae hw)

/-- C.1 for the explicit radial pair at the prescribed boundary charge. -/
theorem sampled_translation (ha : 0 < a) (hb : a < 2) (hζ : IsPrimitiveRoot ζ 3) :
    let q := boundaryCharge a
    let P := (sub_tilt ha hb).map (sampleState q ha hb)
    IsProbabilityMeasure P ∧ Formula P ζ q (speed q a) (4/a^2-2) := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha]
  have ht := radial_translation hq ha hb hζ
  dsimp only at ht
  rw [law_eq hq ha hb] at ht
  exact ht

open Gaussian SequenceLaw Translation

/-- The density and logarithmic modulus in C.2 at every finite degree.
This assertion concerns fixed subcritical parameters. -/
theorem sampled_projection (ha : 0 < a) (hb : a < 2) (hζ : IsPrimitiveRoot ζ 3)
    (M : ℕ) :
    let q := boundaryCharge a
    let P := (sub_tilt ha hb).map (sampleState q ha hb)
    let s := speed q a
    let r := 4/a^2-2
    let Z := expectedPower (K := 2*M) P s r
    (∀ v, Integrable (fun w : TranslationTail.State => perimeterPower s r
      (w, v - firstModes (2*M) w.1)) P) ∧
    Measurable Z ∧ (∀ v, 0 < Z v) ∧
    P.map (fun w => firstModes (2*M) w.1) =
      (modes q (ModeChange.center q a : Vec (2*M))).withDensity (fun v => ENNReal.ofReal (Z v)) ∧
    ∀ v u, |Real.log (Z (v + u)) - Real.log (Z v)| ≤ |r| * s * boundaryNorm u := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha]
  let c : Charges := ⟨boundaryCharge a,boundaryCharge a,a,hq,hq⟩
  obtain ⟨hP,hF⟩ := sampled_translation ha hb hζ
  exact Formula.mode_density (a := c) hF hζ rfl M (by unfold speed; positivity)

/-- C.3 under the same pushforward law. -/
theorem sampled_cosh (ha : 0 < a) (hb : a < 2) (hζ : IsPrimitiveRoot ζ 3)
    {j M n : ℕ} (hjn : j / 2 + 1 = n) (hMn : M < n) :
    let q := boundaryCharge a
    let P := (sub_tilt ha hb).map (sampleState q ha hb)
    let ξ := fun w => pairing (projection coeff n w) (mode j)
    Integrable (fun w => Real.cosh (ξ w)) P ∧
    ∀ᵐ w ∂P, P[fun v => Real.cosh (ξ v) |
        MeasurableSpace.comap (projection coeff M) inferInstance] w ≤
      Real.exp ((1/2 + Real.sqrt 2 * speed q a * (3 + |4/a^2-2|)) / q^2) := by
  have hq : 0 < boundaryCharge a := by linarith [charge_lower ha]
  obtain ⟨hP,hF⟩ := sampled_translation ha hb hζ
  exact hF.conditional_cosh (hζ.norm'_eq_one (by decide)) hq
    (by unfold speed; positivity) hjn hMn

end DiskDet.SubcriticalRadial
end

end

/-! ## PalmModes -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmModes : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmModes : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmModes : Nonempty B := ⟨unitMark⟩
local instance probPalmModes : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

/-! Match the three-mark local chart to the law used in the
finite-mode change-of-measure theorem. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def biasedModes := (sub_tilt ha hb).map (sampleState (boundaryCharge a) ha hb)

instance biased_prob : IsProbabilityMeasure (biasedModes ha hb) :=
  (sampled_translation ha hb target_primitive).1

def parameters {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 < a) : Charges :=
  ⟨p,boundaryCharge a,a,hp,charge_pos ha⟩

theorem biased_admissible {p : ℝ} (hp : 0 < p) :
    Admissible (biasedModes ha hb) (parameters hp ha) (MobiusChart.second target) (4/a^2-2) := by
  refine ⟨target_primitive,?_,(sampled_translation ha hb target_primitive).2⟩
  have hq := charge_pos ha
  change 0 ≤ a * boundaryCharge a / 2
  positivity

def affineModes (a : ℝ) (x : Ω) := affine (boundaryCharge a) a x

def harmonicSum (v : Ω) := Sobolev.observe (∑' j, v j • planeMode j)

def additive (x : Ω) (L : ℝ) :=
  (1 / boundaryCharge a) * (shift a (markedMass ha hb x) 1 + 2/a * Real.log L)

theorem affine_agreement :
    ∀ᵐ x ∂sub_tilt ha hb,
      Summable (fun j => affineModes a x j • planeMode j) ∧
      harmonicSum (affineModes a x) =
        (1 / boundaryCharge a) • harmonicDistribution x +
          (a / boundaryCharge a) • DiskInsertions.logField := by
  rw [sub_tilt_equivalent ha hb]
  filter_upwards [Raw.affine_summable_ae (boundaryCharge a) a,
    Raw.affine_harmonic_ae (boundaryCharge a) a] with x hs he
  refine ⟨hs,?_⟩
  rw [Raw.harmonic_eq hs] at he
  rw [one_div]
  exact he

theorem background_modes :
    ∀ᵐ x ∂sub_tilt ha hb, ∀ L : ℝ≥0,
      (background a L (rawUnit ha hb x)).1 =
        harmonicSum (affineModes a x) + additive ha hb x L • oneImage := by
  filter_upwards [affine_agreement ha hb] with x hx L
  simp only [background,rawUnit,hx.2,additive,smul_add,smul_smul,mul_add,add_smul]
  rw [show 1 / boundaryCharge a * a = a / boundaryCharge a by ring]
  abel_nf

theorem mode_series (A : SmoothBasis) {x : Ω}
    (hs : Summable (fun j => affineModes a x j • planeMode j)) (c : ℝ) :
    coordinates A (harmonicSum (affineModes a x) + c • oneImage) =
      ((0,affineModes a x),c) := by
  have hzero : Tendsto (fun n => Readout.partialSum (bulk A.e) n (0 : Ω)) atTop
      (𝓝 (0 : H0)) := by simp [Readout.partialSum]
  have he : Readout.field id (bulk A.e) (0 : Ω) = 0 := hzero.limUnder_eq
  have ht := coordinates_series A 0 _ c (by rw [he]; exact hzero) hs
  rw [he,zero_add] at ht
  exact ht

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmCenteredLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmCenteredLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmCenteredLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmCenteredLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmCenteredLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis)

def eraseMode (w : H0) := w - (coordinates A w).2 • oneImage

theorem erase_meas : Measurable (eraseMode A) :=
  measurable_id.sub ((measurable_coordinates A).snd.smul measurable_const)

def radialSample (L : ℝ≥0) (x y : Ω) :=
  FixedBoundary.observe (bulk A.e) (background a L (rawUnit ha hb x), y)

theorem erase_sample {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂(sub_tilt ha hb).prod (SequenceLaw.source p), ∀ L,
      eraseMode A (radialSample ha hb A L z.1 z.2).1 =
        centeredSample A (z.2,sampleState (boundaryCharge a) ha hb z.1) := by
  haveI := sub_tilt_probability ha hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (background_modes ha hb),
    Measure.quasiMeasurePreserving_fst.ae (affine_agreement ha hb),
    Measure.quasiMeasurePreserving_snd.ae (bulk_ae A hp)] with z hx hs hy L
  have he := coordinates_series A z.2 (affineModes a z.1) (additive ha hb z.1 L) hy hs.1
  have ht : Readout.field id planeMode (affineModes a z.1) =
      ∑' j, affineModes a z.1 j • planeMode j := hs.1.hasSum.tendsto_sum_nat.limUnder_eq
  change eraseMode A ((background a L (rawUnit ha hb z.1)).1 +
    Readout.field id (bulk A.e) z.2) = Readout.field id (bulk A.e) z.2 +
      Sobolev.observe (Readout.field id planeMode (affineModes a z.1))
  rw [hx,add_comm,← add_assoc,eraseMode,harmonicSum,he,ht]
  simp

theorem centered_identification {p : ℝ} (hp : 0 < p) (L : ℝ≥0) :
    (qDisk A (unitEnsemble ha hb) p a L).toMeasure.map (eraseMode A ∘ Prod.fst) =
      (centeredDisk A (parameters hp ha) (biasedModes ha hb)).toMeasure := by
  haveI := sub_tilt_probability ha hb
  let μ := sub_tilt ha hb
  let ν := SequenceLaw.source p
  let f := background a L ∘ rawUnit ha hb
  let g := sampleState (boundaryCharge a) ha hb
  have hf := (background_continuous a L).measurable.comp (rawUnit_meas ha hb)
  have hg := sampleState_meas (boundaryCharge a) ha hb
  have he : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf measurable_id
  have hd : ν.prod (μ.map g) = (ν.prod μ).map (Prod.map id g) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν μ measurable_id hg
  have ho := FixedBoundary.measurable_observe («B» := Perimeter) (bulk A.e)
  have hr := (erase_meas A).comp (show Measurable (Prod.fst : DiskPair → H0) from measurable_fst)
  rw [qDisk,jointLaw_eq A _ hp,scaled,ProbabilityMeasure.toMeasure_map]
  change ((((μ.map (rawUnit ha hb)).map (background a L)).prod ν).map
    (FixedBoundary.observe (bulk A.e))).map _ =
      (ν.prod (μ.map g)).map (centeredSample A)
  rw [Measure.map_map (background_continuous a L).measurable (rawUnit_meas ha hb),
    he,hd,Measure.map_map hr ho,Measure.map_map (hr.comp ho) (hf.prodMap measurable_id),
    Measure.map_map (measurable_centeredSample A) (measurable_id.prodMap hg),
    ← Measure.prod_swap (μ := μ) (ν := ν),
    Measure.map_map ((measurable_centeredSample A).comp (measurable_id.prodMap hg)) measurable_swap]
  apply Measure.map_congr
  filter_upwards [erase_sample ha hb A hp] with z hz
  exact hz L

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmEnergyChange -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmEnergyChange : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmEnergyChange : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmEnergyChange : Nonempty B := ⟨unitMark⟩
local instance probPalmEnergyChange : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

/-! Center the observed disk by removing the decoded additive mode.
The cutoff determinant here is the explicit energy functional. -/
variable {a d p q : ℝ} (ha : 0 < a) (hb : a < 2) (hd : 0 < d) (he : d < 2)
  (A : SmoothBasis) (hp : 0 < p) (hq : 0 < q)

def globalCentered (p : ℝ) (L : ℝ≥0) : ProbabilityMeasure H0 :=
  (qDisk A (unitEnsemble ha hb) p a L).map
    ((erase_meas A).comp measurable_fst).aemeasurable

theorem centered_eq (L : ℝ≥0) :
    globalCentered ha hb A p L =
      centeredDisk A (parameters hp ha) (biasedModes ha hb) :=
  ProbabilityMeasure.toMeasure_injective (centered_identification ha hb A hp L)

def energyWeighted (L : ℝ≥0) (i : ℕ × ℕ) :=
  let μ := (globalCentered ha hb A p L).toMeasure
  μ.withDensity (DiskDet.Boundary.normalize μ (Change.density A energyDet
    (MobiusChart.second target) (parameters hp ha) (parameters hq hd)
    (biasedModes ha hb) (biasedModes hd he) (4/a^2-2) (4/d^2-2) i))

theorem change_both_energy (L K : ℝ≥0) :
    (∀ i, IsProbabilityMeasure (energyWeighted ha hb hd he A hp hq L i) ∧
      (energyWeighted ha hb hd he A hp hq L i).map (cutoffPair A i) =
        (globalCentered hd he A q K).toMeasure.map (cutoffPair A i)) ∧
    ∃ laws : ℕ × ℕ → ProbabilityMeasure H0,
      (∀ i, (laws i).toMeasure = energyWeighted ha hb hd he A hp hq L i) ∧
      Tendsto laws atTop (𝓝 (globalCentered hd he A q K)) := by
  unfold energyWeighted
  rw [centered_eq ha hb A hp,centered_eq hd he A hq]
  exact Sobolev.Change.change_disk A energyDet_formula (biased_admissible ha hb hp) (biased_admissible hd he hq)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmChartModes -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmChartModes : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmChartModes : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmChartModes : Nonempty B := ⟨unitMark⟩
local instance probPalmChartModes : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

theorem moment_series (A : SmoothBasis) {v : Ω}
    (hs : Summable (fun j => v j • planeMode j)) (c : ℝ) (i : ℕ) :
    readTest (Sobolev.moment i) (harmonicSum v + c • oneImage) = v i := by
  let p := Sobolev.probes A.e A.ortho
  have ht : Tendsto (fun n => Readout.partialSum harmonicImage n v) atTop
      (𝓝 (harmonicSum v)) := by
    have h := hs.hasSum.mapL Sobolev.observe
    simp only [map_smul] at h
    exact h.tendsto_sum_nat
  change p.harmonic i _ = _
  rw [map_add,map_smul,p.harmonic_c,smul_zero,add_zero]
  apply tendsto_nhds_unique ((p.harmonic i).continuous.continuousAt.tendsto.comp ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [Readout.partialSum,map_sum,p.harmonic_w,mul_ite,hn]

theorem chart_sample_modes :
    ∀ᵐ x ∂sub_tilt ha hb, localModes (1/boundaryCharge a,unitChart ha hb x) =
      sampleState (boundaryCharge a) ha hb x := by
  obtain ⟨A⟩ := has_smooth_basis
  filter_upwards [affine_agreement ha hb,background_modes ha hb,
    sample_length (charge_pos ha) ha hb,sub_unit_eq ha hb] with x hs hx hl hu
  apply Prod.ext
  · rw [hl.1]
    funext i
    have h := moment_series A hs.1 (additive ha hb x 1) i
    rw [← show (background a 1 (rawUnit ha hb x)).1 =
      harmonicSum (affineModes a x) + additive ha hb x 1 • oneImage by simpa using hx 1] at h
    simp only [background,NNReal.coe_one,Real.log_one,mul_zero,zero_smul,add_zero,
      map_smul,smul_eq_mul] at h
    change 1 / boundaryCharge a * localRead (Sobolev.moment i) (unitChart ha hb x).1 = _
    rw [← unit_code,localRead_code]
    exact h
  · apply Subtype.ext
    change (sub_unit ha hb x).toMeasure.map rim.symm =
      TranslationTail.length (sampleState (boundaryCharge a) ha hb x)
    rw [hl.2,hu]
    rfl

theorem modes_eq :
    (modesLaw a (radialChart ha hb)).toMeasure = biasedModes ha hb := by
  haveI := sub_tilt_probability ha hb
  rw [modesLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((Measure.dirac (1 / boundaryCharge a)).prod
    ((sub_tilt ha hb).map (unitChart ha hb))).map localModes = _
  rw [Measure.dirac_prod,Measure.map_map continuous_localModes.measurable
      measurable_prodMk_left,Measure.map_map
      (continuous_localModes.measurable.comp measurable_prodMk_left) (unitChart_meas ha hb)]
  exact Measure.map_congr (chart_sample_modes ha hb)

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmHarmonicRecovery -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmHarmonicRecovery : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmHarmonicRecovery : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmHarmonicRecovery : Nonempty B := ⟨unitMark⟩
local instance probPalmHarmonicRecovery : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

/-! The same Borel map works for every perimeter and every bulk charge. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def radialData := KernelLength.data (rawKernel (boundaryCharge a) ha hb)

theorem data_mass :
    ∀ᵐ x ∂sub_tilt ha hb, (radialData ha hb).mass (affineModes a x) =
      markedMass ha hb x := by
  rw [sub_tilt_equivalent ha hb]
  exact mass_sample (charge_pos ha) ha hb

theorem data_constant :
    ∀ᵐ x ∂sub_tilt ha hb, ∀ L : ℝ, 0 < L →
      (radialData ha hb).constant (speed (boundaryCharge a) a) L (affineModes a x) =
        additive ha hb x L := by
  filter_upwards [data_mass ha hb] with x hx L _
  have hq := charge_pos ha
  have hm := (radialData ha hb).pos (affineModes a x)
  rw [hx] at hm
  rw [Raw.constant,hx,additive,Palm.shift,Real.log_div one_ne_zero hm.ne',Real.log_one,speed]
  field_simp
  ring

theorem data_length :
    ∀ᵐ x ∂sub_tilt ha hb,
      TranslationTail.length ((radialData ha hb).state (affineModes a x)) =
        (asRim (sub_unit ha hb x)).toMeasure := by
  filter_upwards [sample_length (charge_pos ha) ha hb,sub_unit_eq ha hb] with x hx hu
  change TranslationTail.length (sampleState (boundaryCharge a) ha hb x) =
    (sub_unit ha hb x).toMeasure.map rim.symm
  rw [hx.2,hu]
  rfl

theorem harmonic_recovery :
    ∃ recov : H0 → Measure BoundaryPoint, Measurable recov ∧
      (∀ h, 0 < recov h univ ∧ recov h univ < ∞) ∧
      ∀ᵐ x ∂sub_tilt ha hb, ∀ L : ℝ≥0, 0 < L →
        recov (harmonicSum (affineModes a x)) =
          ENNReal.ofReal (Real.exp (-speed (boundaryCharge a) a * additive ha hb x L)) •
            (finite (background a L (rawUnit ha hb x)).2).toMeasure := by
  obtain ⟨A⟩ := has_smooth_basis
  let d := radialData ha hb
  refine ⟨d.recover A,d.measurable_recover A,fun h => ?_,?_⟩
  · rw [d.recovery_mass]
    exact ⟨ENNReal.ofReal_pos.mpr (d.pos _), ENNReal.ofReal_lt_top⟩
  filter_upwards [affine_agreement ha hb,data_constant ha hb,data_length ha hb] with x hs hc hl L hL
  have hp := charge_pos ha
  have hL' : 0 < (L : ℝ) := hL
  have he := d.cancel (s := speed (boundaryCharge a) a) (by unfold speed; positivity)
    hL' (affineModes a x)
  rw [hc _ hL',hl,ENNReal.ofReal_coe_nnreal] at he
  rw [harmonicSum,← Raw.harmonic_eq hs.1,Raw.recover,Raw.read_harmonic A hs.1]
  exact he.symm

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmReconstruction -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmReconstruction : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmReconstruction : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmReconstruction : Nonempty B := ⟨unitMark⟩
local instance probPalmReconstruction : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis)

/-- Decode both pieces from the same observed harmonic coefficient sequence. -/
def uncenter (L : ℝ≥0) (w : H0) : DiskPair :=
  let v := Raw.read A w
  (w + (radialData ha hb).constant (speed (boundaryCharge a) a) L v • oneImage,
    dilate L (asPerimeter ((radialData ha hb).unit v)))

theorem uncenter_meas (L : ℝ≥0) : Measurable (uncenter ha hb A L) := by
  have hc : Measurable (fun w => (radialData ha hb).constant
      (speed (boundaryCharge a) a) L (Raw.read A w)) :=
    (measurable_const.sub (((radialData ha hb).measurable_mass.comp
      (Raw.measurable_read A)).log)).div_const _
  have hu : Measurable (fun w => ((radialData ha hb).unit (Raw.read A w) :
      ProbabilityMeasure BoundaryPoint)) :=
    (radialData ha hb).measurable_unit.comp (Raw.measurable_read A)
  exact (measurable_id.add (hc.smul measurable_const)).prodMk
    ((continuous_dilate L).measurable.comp
      ((show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp hu))

theorem rebuild_sample {p : ℝ} (hp : 0 < p) :
    ∀ᵐ z ∂(sub_tilt ha hb).prod (SequenceLaw.source p), ∀ L : ℝ≥0, 0 < L →
      uncenter ha hb A L (centeredSample A (z.2,sampleState (boundaryCharge a) ha hb z.1)) =
        radialSample ha hb A L z.1 z.2 := by
  haveI := sub_tilt_probability ha hb
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (background_modes ha hb),
    Measure.quasiMeasurePreserving_fst.ae (affine_agreement ha hb),
    Measure.quasiMeasurePreserving_fst.ae (data_constant ha hb),
    Measure.quasiMeasurePreserving_fst.ae (data_length ha hb),
    Measure.quasiMeasurePreserving_snd.ae (bulk_ae A hp)] with z hx hs hc hl hy L hL
  have he := coordinates_series A z.2 (affineModes a z.1) 0 hy hs.1
  rw [zero_smul,add_zero] at he
  let w := centeredSample A (z.2,sampleState (boundaryCharge a) ha hb z.1)
  have hw : w = Readout.field id (bulk A.e) z.2 + harmonicSum (affineModes a z.1) := by
    have ht : Readout.field id planeMode (affineModes a z.1) =
        ∑' j, affineModes a z.1 j • planeMode j := hs.1.hasSum.tendsto_sum_nat.limUnder_eq
    exact congrArg (fun v => Readout.field id (bulk A.e) z.2 + Sobolev.observe v) ht
  have hr : Raw.read A w = affineModes a z.1 := by
    rw [Raw.read,hw,harmonicSum,he]
  have hu : ((radialData ha hb).unit (affineModes a z.1) : ProbabilityMeasure BoundaryPoint) =
      asRim (sub_unit ha hb z.1) := ProbabilityMeasure.toMeasure_injective hl
  change uncenter ha hb A L w = _
  simp only [uncenter,hr,hu,hc L hL]
  simp only [hw,radialSample,FixedBoundary.observe,hx]
  exact Prod.ext (by abel_nf) rfl

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmRestoredLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ComplexConjugate BoundedContinuousFunction
noncomputable section
namespace DiskDet.TripleAction.Palm
open RadialPairMoment UniformEmbedding HarmonicMass RadialMeasure HarmonicKernel MobiusChart
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
local notation "Ω" => (ℕ → ℝ)
local notation "B" => UniformEmbedding.Boundary
local notation "R" => (Ω × Measure B)
local notation "Irad" => Set.Ico (0 : ℝ) 1
local instance bCountPalmRestoredLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmRestoredLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmRestoredLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmRestoredLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

open NearCritical SubcriticalRadial
open ModeChange.Subcritical Sobolev.Change

variable {a : ℝ} (ha : 0 < a) (hb : a < 2) (A : SmoothBasis)
  {p : ℝ} (hp : 0 < p)

theorem radialSample_law (L : ℝ≥0) (hp : 0 < p) :
    (qDisk A (unitEnsemble ha hb) p a L).toMeasure =
      ((sub_tilt ha hb).prod (SequenceLaw.source p)).map
        (Function.uncurry (radialSample ha hb A L)) := by
  haveI := sub_tilt_probability ha hb
  let μ := sub_tilt ha hb
  let ν := SequenceLaw.source p
  let f := background a L ∘ rawUnit ha hb
  have hf := (background_continuous a L).measurable.comp (rawUnit_meas ha hb)
  have he : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf measurable_id
  rw [qDisk,jointLaw_eq A _ hp,scaled,ProbabilityMeasure.toMeasure_map]
  change (((μ.map (rawUnit ha hb)).map (background a L)).prod ν).map _ = _
  rw [Measure.map_map (background_continuous a L).measurable (rawUnit_meas ha hb),
    he,Measure.map_map (FixedBoundary.measurable_observe _)
      (hf.prodMap measurable_id)]
  rfl

include hp in
theorem rebuild_left_inverse {L : ℝ≥0} (hL : 0 < L) :
    ∀ᵐ z ∂(qDisk A (unitEnsemble ha hb) p a L).toMeasure,
      uncenter ha hb A L (eraseMode A z.1) = z := by
  have hm : Measurable (Function.uncurry (radialSample ha hb A L)) :=
    (FixedBoundary.measurable_observe (bulk A.e)).comp
      (((background_continuous a L).measurable.comp (rawUnit_meas ha hb)).prodMap measurable_id)
  rw [radialSample_law ha hb A L hp]
  haveI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  have hg := (uncenter_meas ha hb A L).comp ((erase_meas A).comp
    (show Measurable (Prod.fst : DiskPair → H0) from measurable_fst))
  apply (ae_map_iff hm.aemeasurable ((isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
    (hg.prodMk measurable_id))).mpr
  filter_upwards [erase_sample ha hb A hp,rebuild_sample ha hb A hp] with z he hr
  exact (congrArg (uncenter ha hb A L) (he L)).trans (hr L hL)

include hp in
theorem restored_law (K : ℝ≥0) {L : ℝ≥0} (hL : 0 < L) :
    (globalCentered ha hb A p K).toMeasure.map (uncenter ha hb A L) =
      (qDisk A (unitEnsemble ha hb) p a L).toMeasure := by
  rw [centered_eq ha hb A hp K,← centered_eq ha hb A hp L,
    globalCentered,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (uncenter_meas ha hb A L) ((erase_meas A).comp measurable_fst)]
  exact (Measure.map_congr (show uncenter ha hb A L ∘ (eraseMode A ∘ Prod.fst) =ᵐ[_] id from
    rebuild_left_inverse ha hb A hp hL)).trans Measure.map_id

end DiskDet.TripleAction.Palm

end
end
