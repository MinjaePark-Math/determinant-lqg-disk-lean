import DiskDet.PalmLengthMixture
import DiskDet.FullDiskEmbedding
import DiskDet.PalmSupport
import Mathlib.Analysis.Complex.AbsMax
import DiskDet.PalmGeometry

/-! ## PalmWeakLength -/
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
local instance bCountPalmWeakLength : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmWeakLength : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmWeakLength : Nonempty B := ⟨unitMark⟩
local instance probPalmWeakLength : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! Pass from evaluation-measurable circle measures to the weak Borel space
of perimeters, with a left inverse on the entire finite cone. -/
def asRim (v : ProbabilityMeasure B) : ProbabilityMeasure BoundaryPoint :=
  v.map rim.symm.continuous.measurable.aemeasurable

theorem rim_meas : Measurable asRim :=
  Measurable.subtype_mk ((Measure.measurable_map rim.symm rim.symm.continuous.measurable).comp
    measurable_subtype_coe)

theorem rim_length (v : ProbabilityMeasure B) :
    length (asPerimeter (asRim v)) = v.toMeasure := by
  change (v.toMeasure.map rim.symm).map rim = _
  rw [Measure.map_map rim.continuous.measurable rim.symm.continuous.measurable,
    show rim ∘ rim.symm = id from funext rim.apply_symm_apply,Measure.map_id]

open Classical in
def probabilityPart (μ : Measure B) : ProbabilityMeasure B :=
  if h : μ univ ≠ 0 ∧ μ univ ≠ ∞ then
    ⟨DiskDet.Boundary.unitPerimeter μ,by
      constructor
      rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul,
        ENNReal.inv_mul_cancel h.1 h.2]⟩
  else diracProba unitMark

theorem probabilityPart_meas : Measurable probabilityPart := by
  classical
  have hu : Measurable (fun μ : Measure B => μ univ) := Measure.measurable_coe MeasurableSet.univ
  have he : MeasurableSet {μ : Measure B | μ univ ≠ 0 ∧ μ univ ≠ ∞} :=
    (hu (measurableSet_singleton 0)).compl.inter (hu (measurableSet_singleton ∞)).compl
  suffices Measurable (fun μ => (probabilityPart μ).toMeasure) from this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have H (μ : Measure B) : (probabilityPart μ).toMeasure s =
      if μ univ ≠ 0 ∧ μ univ ≠ ∞ then (μ univ)⁻¹ * μ s
      else (diracProba unitMark).toMeasure s := by
    unfold probabilityPart
    split
    · exact Measure.smul_apply _ _ _
    · rfl
  simp_rw [H]
  exact Measurable.ite he (hu.inv.mul (Measure.measurable_coe hs)) measurable_const

def pack (μ : Measure B) : Perimeter :=
  dilate (μ univ).toNNReal (asPerimeter (asRim (probabilityPart μ)))

theorem pack_meas : Measurable pack :=
  dilation_cont.measurable.comp
    ((Measure.measurable_coe MeasurableSet.univ).ennreal_toNNReal.prodMk
      ((show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
        (rim_meas.comp probabilityPart_meas)))

theorem pack_length (μ : Measure B) [IsFiniteMeasure μ] : length (pack μ) = μ := by
  rw [pack,length_dilate,rim_length,ENNReal.coe_toNNReal (measure_ne_top μ _)]
  by_cases h : μ univ = 0
  · rw [h,zero_smul,Measure.measure_univ_eq_zero.mp h]
  rw [probabilityPart,dif_pos ⟨h,measure_ne_top μ _⟩]
  change μ univ • ((μ univ)⁻¹ • μ) = μ
  rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top μ _),one_smul]

theorem length_injective : Function.Injective length := by
  intro ν ρ h
  apply Subtype.ext
  exact (back ν).symm.trans ((congrArg (Measure.map rim.symm) h).trans (back ρ))

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmUniqueness -/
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
local instance bCountPalmUniqueness : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmUniqueness : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmUniqueness : Nonempty B := ⟨unitMark⟩
local instance probPalmUniqueness : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! A sequence of circles approaching the boundary, sampled densely on each,
determines an arbitrary harmonic function throughout the disk. -/
open Sobolev InnerProductSpace

theorem le_of_circle {f g : ℂ → ℝ} (hf : HarmonicOnNhd f D) (hg : HarmonicOnNhd g D)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (he : EqOn f g (sphere 0 r))
    {z : ℂ} (hz : ‖z‖ < r) : f z ≤ g z := by
  obtain ⟨F,hF,hf'⟩ := harmonic_is_realOfHolomorphic hf
  obtain ⟨G,hG,hg'⟩ := harmonic_is_realOfHolomorphic hg
  let u := fun w => Complex.exp (F w - G w)
  have hu : AnalyticOnNhd ℂ u D := fun w hw => ((hF w hw).sub (hG w hw)).cexp
  have hsub : closure (ball (0 : ℂ) r) ⊆ D := closure_ball_subset_closedBall.trans
    (closedBall_subset_ball hr')
  have hd : DiffContOnCl ℂ u (ball 0 r) :=
    ⟨(hu.differentiableOn.mono (ball_subset_ball hr'.le)),hu.continuousOn.mono hsub⟩
  have hbound (w : ℂ) (hw : w ∈ frontier (ball (0 : ℂ) r)) : ‖u w‖ ≤ 1 := by
    have hi := hsub (frontier_subset_closure hw)
    rw [frontier_ball _ hr.ne'] at hw
    simp only [u,Complex.norm_exp,Complex.sub_re,hf' hi,hg' hi,he hw,sub_self,Real.exp_zero,
      le_refl]
  have hi : z ∈ D := mem_ball_zero_iff.mpr (hz.trans hr')
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound
    (subset_closure (mem_ball_zero_iff.mpr hz))
  simpa only [u,Complex.norm_exp,Complex.sub_re,hf' hi,hg' hi,Real.exp_le_one_iff,sub_nonpos]
    using h

theorem equal_on_rays {f g : ℂ → ℝ} (hf : HarmonicOnNhd f D) (hg : HarmonicOnNhd g D)
    (he : ∀ i, f (rays i) = g (rays i)) : EqOn f g D := by
  intro z hz
  obtain ⟨n,hn⟩ := (radius_limit.eventually
    (Ioi_mem_nhds (mem_ball_zero_iff.mp hz))).exists
  have hr : 0 < radiusAt n := lt_of_le_of_lt (norm_nonneg z) hn
  have hct (u : ℂ → ℝ) (hu : HarmonicOnNhd u D) :
      Continuous (fun v => u (pt n v)) := by
    have hc : ContinuousOn u D := fun w hw => (hu w hw).1.continuousAt.continuousWithinAt
    exact hc.comp_continuous (show Continuous (pt n) by unfold pt; fun_prop)
      (fun v => mem_ball_zero_iff.mpr (pt_lt n v))
  have hc := (denseRange_denseSeq B).equalizer (hct f hf) (hct g hg)
    (by
      funext j
      simpa only [rays,allRays,Nat.unpair_pair,Function.comp_apply] using he (Nat.pair n j))
  have hs : EqOn f g (sphere 0 (radiusAt n)) := by
    intro w hw
    have hw' : ‖w‖ = radiusAt n := by simpa [mem_sphere] using hw
    let v : B := ⟨w / (radiusAt n : ℂ),by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hw',div_self hr.ne']⟩
    have ev : pt n v = w := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
    exact (congrArg f ev.symm).trans ((congrFun hc v).trans (congrArg g ev))
  exact le_antisymm (le_of_circle hf hg hr (r_lt n) hs hn)
    (le_of_circle hg hf hr (r_lt n) hs.symm hn)

end DiskDet.TripleAction.Palm

end
end

/-! ## HarmonicWeylLaw -/
section
/-! # Harmonic Weyl invariance in the local negative Sobolev space

The sequence law determines the local distribution on the conull
set of continuous harmonic representatives. We never evaluate a
general distribution at a point.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1

theorem test_integrable {F : ℂ → ℝ} (h : ContinuousOn F D) (f : Test) :
    IntegrableOn (fun z => F z * f.val z) D := by
  apply Integrable.integrableOn
  have hs : Function.support (fun z => F z * f.val z) ⊆ tsupport f.val := by
    intro z hz
    exact subset_tsupport _ (show f.val z ≠ 0 from fun he => hz (by simp [he]))
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  exact ((h.mono (inside f)).mul (smooth f).continuous.continuousOn).integrableOn_compact
    (compact f)

def localH (q : ℝ) (p : HarmonicSample) : LocalDual :=
  localCode ((1/q) • harmonicDistribution p.1 + p.2 • oneImage)

theorem localH_meas (q : ℝ) : Measurable (localH q) :=
  measurable_localCode.comp ((measurable_const.smul
    (measurable_harmonicDistribution.comp measurable_fst)).add
      (measurable_snd.smul measurable_const))

def regularH (p : HarmonicSample) : Prop :=
  Represents (harmonicDistribution p.1) (field p.1) ∧ ContinuousOn (field p.1) D

theorem regularH_ae (q : ℝ) : ∀ᵐ p ∂harmonicSource q, regularH p := by
  letI : SigmaFinite (constantLaw q) := by unfold constantLaw; infer_instance
  unfold harmonicSource
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae harmonic_represents] with p hp
  exact ⟨hp.1,fun z hz => (hp.2.1 z hz).1.continuousAt.continuousWithinAt⟩

theorem plain_cont (q : ℝ) {x : HarmonicSample} (h : regularH x) :
    ContinuousOn (plainH q x) D := (h.2.div_const q).add continuousOn_const

theorem plain_read (q : ℝ) {x : HarmonicSample} (h : regularH x) (f : Test) :
    localRead f (localH q x) = ∫ z in D, plainH q x z * f.val z := by
  rw [localH,localRead_code,map_add,map_smul,map_smul,h.1,oneImage,read_plane]
  simp only [plainH,add_mul,one_mul,div_eq_inv_mul,smul_eq_mul,mul_assoc]
  rw [integral_add ((test_integrable h.2 f).const_mul _) (((smooth f).continuous.integrable_of_hasCompactSupport
    (compact f)).integrableOn.const_mul _),integral_const_mul,integral_const_mul]

theorem log_cont (t g : Triple) : ContinuousOn (logTerm t g) D :=
  (log_extension t g).choose.continuous.continuousOn.congr (log_extension t g).choose_spec.symm

theorem moved_cont (t g : Triple) (q : ℝ) {x : HarmonicSample} (h : regularH x) :
    ContinuousOn (movedH t g q x) D :=
  ((plain_cont q h).comp (differentiableOn_normalize t g).continuousOn (auto_map t g)).add
    (log_cont t g)

theorem moved_read (t g : Triple) (q : ℝ) {x : HarmonicSample} (h : regularH x) (f : Test) :
    localRead f (change t (localH q x) g) = ∫ z in D, movedH t g q x z * f.val z := by
  change localRead f (pull g t (localH q x) + localCode (logField t g)) = _
  rw [map_add,pull_read,localRead_code,logField_read,plain_read q h,test_change]
  have hc := (plain_cont q h).comp (differentiableOn_normalize t g).continuousOn (auto_map t g)
  simp only [movedH,add_mul]
  exact (integral_add (test_integrable hc f) (test_integrable (log_cont t g) f)).symm

theorem harm_observations (t g : Triple) (q : ℝ) (z : ℕ → D) (hd : DenseRange z)
    {x y : HarmonicSample} (hx : regularH x) (hy : regularH y)
    (he : pointSeq (fun i => z i) (plainH q) x = pointSeq (fun i => z i) (movedH t g q) y) :
    localH q x = change t (localH q y) g := by
  have he' := hd.equalizer (continuousOn_iff_continuous_restrict.mp (plain_cont q hx))
    (continuousOn_iff_continuous_restrict.mp (moved_cont t g q hy)) he
  apply dual_ext
  intro f
  rw [plain_read q hx,moved_read t g q hy]
  exact setIntegral_congr_fun measurableSet_ball fun w hw =>
    congrArg (· * f.val w) (congrFun he' ⟨w,hw⟩)

def harmonicLaw (q : ℝ) := (harmonicSource q).map (localH q)

theorem harmonic_invariant (t g : Triple) {q : ℝ} (hq : 0 < q) :
    MeasurePreserving (fun w => change t w g) (harmonicLaw q) (harmonicLaw q) := by
  have hm : Measurable (fun w => change t w g) := (weyl_cont t g).measurable
  refine ⟨hm,?_⟩
  rw [harmonicLaw,Measure.map_map hm (localH_meas q)]
  symm
  let zeroD : D := ⟨0,mem_ball_self one_pos⟩
  letI : Nonempty D := ⟨zeroD⟩
  let z : ℕ → D := fun n => Nat.casesOn n zeroD (denseSeq D)
  have hd : DenseRange z := (denseRange_denseSeq D).mono (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩)
  let v := fun i => (z i).val
  have hv (i) : v i ∈ D := (z i).property
  let f := pointSeq v (plainH q)
  let k := pointSeq v (movedH t g q)
  have hf : AEMeasurable f (harmonicSource q) := plain_meas hv q
  have hk : AEMeasurable k (harmonicSource q) := moved_meas t g hv q
  have he : (harmonicSource q).map (hf.mk f) = (harmonicSource q).map (hk.mk k) := by
    rw [← Measure.map_congr hf.ae_eq_mk,← Measure.map_congr hk.ae_eq_mk]
    exact harmonic_path_law t g hq hv rfl
  let A := {x | regularH x ∧ f x = hf.mk f x ∧ k x = hk.mk k x}
  have ha : ∀ᵐ x ∂harmonicSource q, x ∈ A :=
    (regularH_ae q).and (hf.ae_eq_mk.and hk.ae_eq_mk)
  apply obs_equal hf.measurable_mk hk.measurable_mk (localH_meas q)
    (hm.comp (localH_meas q)) he ha
  intro x hx y hy e
  exact harm_observations t g q z hd hx.1 hy.1 (hx.2.1.trans (e.trans hy.2.2.symm))
end DiskDet.TripleAction

end
end

/-! ## DiskConformalLaw -/
section
/-! # Proposition 2.3 for the full infinite disk measure

We split off the independent Dirichlet field on the explicit product
space. No assumption on a chaos limit or on a uniform embedding is used.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open PerimeterDraw SequenceLaw

def residualCode (z : CriticalLocalization.HarmonicSample) :=
  localCode (shifted z.1 z.2)

theorem residualCode_meas : Measurable residualCode :=
  measurable_localCode.comp shifted_meas

theorem harmonic_identify {b : ℝ} (hb : 0 < b) :
    ((constantLaw b).prod (source b)).map residualCode = harmonicLaw b := by
  let W := fun z : HarmonicSample => localCode (common b z.2 z.1)
  have hw : Measurable W := measurable_localCode.comp
    ((measurable_const.smul ((Readout.measurable_field id harmonicImage).comp measurable_fst)).add
      (measurable_snd.smul measurable_const))
  have he : harmonicLaw b = (harmonicSource b).map W := by
    apply Measure.map_congr
    letI : SigmaFinite (constantLaw b) := by unfold constantLaw; infer_instance
    unfold harmonicSource
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae harmonicDistribution_ae] with z hz
    simp only [localH,W,common,hz]
  rw [he,harmonicSource,← standard_source]
  apply Measure.ext_of_lintegral
  intro F hf
  rw [lintegral_map hf residualCode_meas,lintegral_map hf hw,
    lintegral_prod _ (show Measurable (fun z => F (residualCode z)) from hf.comp residualCode_meas).aemeasurable,
    lintegral_prod_symm _ (show Measurable (fun z => F (W z)) from hf.comp hw).aemeasurable]
  apply lintegral_congr
  intro c
  have hh : Measurable (shifted c) :=
    (Readout.measurable_field id harmonicImage).add measurable_const
  have h := congrArg (fun μ => ∫⁻ x, F (localCode x) ∂μ) (shifted_law hb c)
  dsimp only at h
  have hm : Measurable (fun x => F (localCode x)) := hf.comp measurable_localCode
  rw [lintegral_map hm hh,lintegral_map hm (common_meas b c)] at h
  exact h

instance harm_sfinite (b : ℝ) : SFinite (harmonicLaw b) := by
  unfold harmonicLaw harmonicSource constantLaw Loops.coordinateLaw
  infer_instance

def restoreH (p : ℝ) (z : LocalDual × H0) := z.1 + (1/p) • localCode z.2

theorem restoreH_meas (p : ℝ) : Measurable (restoreH p) :=
  measurable_fst.add (measurable_const.smul (measurable_localCode.comp measurable_snd))

theorem split_local (B : SmoothBasis) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    localLaw B p b =
      ((harmonicLaw b).prod (gaussianLaw B.e).toMeasure).map (restoreH p) := by
  have hg : (gaussianLaw B.e).toMeasure = (source 1).map (Readout.field id (bulk B.e)) := rfl
  have hf := residualCode_meas.prodMap (Readout.measurable_field id (bulk B.e))
  rw [← harmonic_identify hb,hg,Measure.map_prod_map _ _ residualCode_meas
    (Readout.measurable_field id (bulk B.e)),← separate_law,
    Measure.map_map hf separate_meas,Measure.map_map (restoreH_meas p) (hf.comp separate_meas),
    localLaw,← (coupled_law B hp b).map_eq,
    Measure.map_map measurable_localCode (coupled_law B hp b).measurable]
  apply Measure.map_congr
  filter_upwards [coupled_bulk B p b] with z hz
  change localCode (coupled B p z) =
    localCode (residual z) + (1/p) • localCode (Readout.field id (bulk B.e) z.1.1)
  rw [hz,map_add,map_smul]

/-- Invariance allowing different smooth orthonormal bases on the two sides. -/
theorem disk_conformal (t g : Triple) (B A : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) :
    MeasurePreserving (fun w => change t w g) (localLaw B p b) (localLaw A p b) := by
  have hh := harmonic_invariant t g hb
  have hg := gff_preserving g t B A
  refine ⟨hh.measurable,?_⟩
  have h := Measure.map_prod_map (harmonicLaw b) (gaussianLaw B.e).toMeasure
    hh.measurable hg.measurable
  rw [hh.map_eq,hg.map_eq] at h
  rw [split_local B hp hb,split_local A hp hb,h,
    Measure.map_map hh.measurable (restoreH_meas p),
    Measure.map_map (restoreH_meas p) (hh.measurable.prodMap hg.measurable)]
  apply Measure.map_congr
  filter_upwards with z
  change pull g t (z.1 + (1/p) • localCode z.2) + localCode (logField t g) =
    pull g t z.1 + localCode (logField t g) + (1/p) • localCode ((onDensity g t).adjoint z.2)
  rw [map_add,map_smul,pull_code,add_right_comm]

theorem disk_invariant (t g : Triple) (B : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) :
    MeasurePreserving (fun w => change t w g) (localLaw B p b) (localLaw B p b) :=
  disk_conformal t g B B hp hb

theorem disk_basis_independent (B A : SmoothBasis) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) : localLaw B p b = localLaw A p b := by
  have h := (disk_conformal target target B A hp hb).map_eq
  simp only [change_id] at h
  exact Measure.map_id.symm.trans h
end DiskDet.TripleAction

end
end

/-! ## RecoveryConformalInvariance -/
section
/-! # Conformal invariance stated using test functions, without group coordinates

For a biholomorphism ψ with inverse φ, pullback of a distribution is
specified using the density |φ'|² · f ∘ φ, extended by zero. The unique
operation with this pairing and the log derivative term preserves the
two-charge law.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1

def WeylPull (ψ φ : ℂ → ℂ) (A : LocalDual → LocalDual) : Prop :=
  ∀ f : Test, ∃ h : Test,
    h.val = D.indicator (fun z => ‖deriv φ z‖ ^ 2 * f.val (φ z)) ∧
    ∀ w, localRead f (A w) = localRead h w + ∫ z in D, Real.log ‖deriv ψ z‖ * f.val z

theorem weyl_unique {ψ φ : ℂ → ℂ} {A A' : LocalDual → LocalDual}
    (h : WeylPull ψ φ A) (h' : WeylPull ψ φ A') : A = A' := by
  funext w
  apply dual_ext
  intro f
  obtain ⟨k,hk,e⟩ := h f
  obtain ⟨l,hl,e'⟩ := h' f
  rw [e,e',show k = l from Subtype.ext (hk.trans hl.symm)]

theorem weyl_test (t g : Triple) {ψ φ : ℂ → ℂ}
    (hp : EqOn ψ (normalize t g) D) (hi : EqOn φ (normalize g t) D) :
    WeylPull ψ φ (fun w => change t w g) := by
  intro f
  refine ⟨densityTest g t f,?_,?_⟩
  · funext z
    by_cases hz : z ∈ D
    · have h := hi.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      rw [indicator_of_mem hz,density_eval g t f hz,h.deriv_eq,hi hz]
    · exact (image_eq_zero_of_notMem_tsupport (fun h => hz (inside _ h))).trans
        (indicator_of_notMem hz _).symm
  · intro w
    change localRead f (pull g t w + localCode (logField t g)) = _
    rw [map_add,pull_read,localRead_code,logField_read]
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    exact congrArg (fun v : ℂ => Real.log ‖v‖ * f.val z)
      (hp.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq.symm

/-- Proposition 2.3, simultaneously for every positive bulk and boundary charge.
Only the values of ψ and φ in the open disk are specified. -/
theorem conformal_invariance {ψ φ : ℂ → ℂ}
    (hp : DifferentiableOn ℂ ψ D) (hi : DifferentiableOn ℂ φ D)
    (hm : MapsTo ψ D D) (hn : MapsTo φ D D) (he : LeftInvOn φ ψ D) :
    ∃! A : LocalDual → LocalDual, WeylPull ψ φ A ∧
      ∀ (B : SmoothBasis) (p b : ℝ), 0 < p → 0 < b →
        MeasurePreserving A (localLaw B p b) (localLaw B p b) := by
  obtain ⟨g,hg,_⟩ := classify target hp hi hm hn he
  have hk : EqOn φ (normalize g target) D := by
    intro z hz
    have hs := auto_map g target hz
    have h := he hs
    rw [hg hs,normalize_inverse g target (mem_ball_zero_iff.mp hz).le] at h
    exact h
  have hw := weyl_test target g hg hk
  exact ⟨_,⟨hw,fun B _ _ => disk_invariant target g B⟩,fun _ h => weyl_unique h.1 hw⟩
end DiskDet.TripleAction

end
end

/-! ## HarmonicReadback -/
section
/-! # Recovery of the harmonic observations from the local disk law

This keeps the actual additive constant, before restriction, and
computes its value after any fixed conformal change of chart.
-/
open MeasureTheory Set Filter Topology TopologicalSpace ProbabilityTheory Metric
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
namespace DiskDet.TripleAction
open MobiusChart CriticalLocalization Sobolev HarmonicMass HarmonicKernel TwoCharge
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
local notation "Pstd" => Loops.coordinateLaw 1
open PerimeterDraw SequenceLaw

local instance constant_sigma (b : ℝ) : SigmaFinite (constantLaw b) := by
  unfold constantLaw
  infer_instance

def FourierRead (b : ℝ) (w : LocalDual) : HarmonicSample :=
  (fun j => b * localRead (moment j) w, localRead average w)

theorem fourier_meas (b : ℝ) : Measurable (FourierRead b) :=
  (measurable_pi_lambda _ fun j => measurable_const.mul
    (localRead (moment j)).continuous.measurable).prodMk (localRead average).continuous.measurable

theorem fourier_ae (B : SmoothBasis) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂harmonicSource b, FourierRead b (localH b x) = x := by
  have hc := annihilate_series harmonicImage harmonic_summable (readTest average)
    (probes B.e B.ortho).constant_w one_pos
  have hr := FixedBoundary.recover_bulk harmonicImage harmonic_summable
    (fun i => readTest (moment i)) (probes B.e B.ortho).harmonic_w one_pos
  rw [standard_source] at hc hr
  unfold harmonicSource
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae harmonicDistribution_ae,
    Measure.quasiMeasurePreserving_fst.ae hc,Measure.quasiMeasurePreserving_fst.ae hr] with x hx h k
  apply Prod.ext
  · funext i
    change b * localRead (moment i) (localH b x) = x.1 i
    have hi : readTest (moment i) (Readout.field id harmonicImage x.1) = x.1 i := congrFun k i
    have hz : readTest (moment i) oneImage = 0 := (probes B.e B.ortho).harmonic_c i
    rw [localH,localRead_code,map_add,map_smul,map_smul,hx,hi,hz,smul_zero,add_zero,smul_eq_mul,
      ← mul_assoc,one_div,mul_inv_cancel₀ hb.ne',one_mul]
  · have hu : readTest average oneImage = 1 := (probes B.e B.ortho).constant_c
    change localRead average (localH b x) = x.2
    rw [localH,localRead_code,map_add,map_smul,map_smul,hx,h,hu,smul_zero,zero_add,
      smul_eq_mul,mul_one]

theorem localH_harmonic {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂harmonicLaw b, LocalHarmonic w := by
  rw [← harmonic_identify hb]
  apply (ae_map_iff residualCode_meas.aemeasurable isClosed_localHarmonic.measurableSet).mpr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (weakHarmonic_series hb)] with z hz
  exact (localHarmonic_code _).mpr (hz.add (weakHarmonic_one.smul z.1))

theorem moved_zero (t g : Triple) (B : SmoothBasis) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂harmonicSource b,
      localRead average (change t (localH b x) g) = movedH t g b x 0 := by
  letI : Nonempty D := ⟨⟨0,mem_ball_self one_pos⟩⟩
  let z : ℕ → D := fun n => Nat.casesOn n ⟨0,mem_ball_self one_pos⟩ (denseSeq D)
  have hd : DenseRange z := (denseRange_denseSeq D).mono (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩)
  let v := fun i => (z i).val
  have hv (i) : v i ∈ D := (z i).property
  let f := pointSeq v (plainH b)
  let k := pointSeq v (movedH t g b)
  have hf : AEMeasurable f (harmonicSource b) := plain_meas hv b
  have hk : AEMeasurable k (harmonicSource b) := moved_meas t g hv b
  have he : (harmonicSource b).map (hf.mk f) = (harmonicSource b).map (hk.mk k) := by
    rw [← Measure.map_congr hf.ae_eq_mk,← Measure.map_congr hk.ae_eq_mk]
    exact harmonic_path_law t g hb hv rfl
  let A := {x | regularH x ∧ f x = hf.mk f x ∧ k x = hk.mk k x}
  have ha : ∀ᵐ x ∂harmonicSource b, x ∈ A :=
    (regularH_ae b).and (hf.ae_eq_mk.and hk.ae_eq_mk)
  let F := fun x => (localRead average (localH b x), hf.mk f x 0)
  let G := fun x => (localRead average (change t (localH b x) g), hk.mk k x 0)
  have hF : Measurable F := ((localRead average).continuous.measurable.comp
    (localH_meas b)).prodMk ((measurable_pi_apply 0).comp hf.measurable_mk)
  have hG : Measurable G := ((localRead average).continuous.measurable.comp
    ((weyl_cont t g).measurable.comp (localH_meas b))).prodMk
    ((measurable_pi_apply 0).comp hk.measurable_mk)
  have eq : (harmonicSource b).map F = (harmonicSource b).map G := by
    apply obs_equal hf.measurable_mk hk.measurable_mk hF hG he ha
    intro x hx y hy e
    exact Prod.ext (congrArg (localRead average)
      (harm_observations t g b z hd hx.1 hy.1 (hx.2.1.trans (e.trans hy.2.2.symm)))) (congrFun e 0)
  have hh : ∀ᵐ p ∂(harmonicSource b).map G, p.1 = p.2 := by
    rw [← eq]
    apply (ae_map_iff hF.aemeasurable (measurableSet_eq_fun measurable_fst measurable_snd)).mpr
    filter_upwards [fourier_ae B hb,hf.ae_eq_mk] with x hx hm
    change localRead average (localH b x) = hf.mk f x 0
    rw [← hm,show localRead average (localH b x) = x.2 from congrArg Prod.snd hx]
    change x.2 = field x.1 0 / b + x.2
    rw [field_zero,zero_div,zero_add]
  filter_upwards [(ae_map_iff hG.aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_snd)).mp hh,hk.ae_eq_mk] with x hx hm
  exact hx.trans (congrFun hm 0).symm
end DiskDet.TripleAction

end
end

/-! ## PalmFieldDecoder -/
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
local instance bCountPalmFieldDecoder : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmFieldDecoder : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmFieldDecoder : Nonempty B := ⟨unitMark⟩
local instance probPalmFieldDecoder : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

/-! Decode the local harmonic field itself, on a measurable conull set
of centered observations. No point evaluations on arbitrary distributions. -/
open Sobolev InnerProductSpace

def regularSample (x : Ω) : Prop :=
  x ∉ exceptional ∧ Represents (harmonicDistribution x) (field x) ∧
    HarmonicOnNhd (field x) D ∧ field x 0 = 0

theorem regularSample_ae : ∀ᵐ x ∂Pstd, regularSample x :=
  regular_ae.and harmonic_represents

theorem regular_read {x : Ω} (hx : regularSample x) (i : ℕ) :
    observe x i = field x (rays i) := obs_eq hx.1 (rays_lt i)

theorem recenter_read {x : Ω} (hx : regularSample x) (c : ℝ) :
    recenter (fun i => observe x i + c) = observe x := by
  have h₀ : observe x 0 = 0 := by rw [regular_read hx,rays_zero,hx.2.2.2]
  funext i
  simp [recenter,h₀]

theorem field_separation {x y : Ω} (hx : regularSample x) (hy : regularSample y)
    (he : observe x = observe y) : harmonicDistribution x = harmonicDistribution y := by
  have hh := equal_on_rays hx.2.2.1 hy.2.2.1 (fun i => by
    rw [← regular_read hx,← regular_read hy,he])
  apply localCode_injective
  apply dual_ext
  intro t
  rw [localRead_code,localRead_code,hx.2.1,hy.2.1]
  exact setIntegral_congr_fun measurableSet_ball fun z hz => congrArg (· * t.val z) (hh hz)

theorem center_reader :
    ∃ J : Ω → H0, Measurable J ∧ ∀ᵐ x ∂Pstd, J (observe x) = harmonicDistribution x := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp regularSample_ae)
  have h (x) (hx : x ∉ N) : regularSample x := by_contra fun hn => hx (hN hn)
  exact decode observe_meas measurable_harmonicDistribution hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hz) (fun x hx y hy => field_separation (h x hx) (h y hy))

def toH (v : Ω) : H0 := center_reader.choose (recenter v) + v 0 • oneImage

theorem toH_meas : Measurable toH :=
  (center_reader.choose_spec.1.comp (show Measurable recenter from
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0))).add
    ((measurable_pi_apply 0).smul measurable_const)

theorem toH_plain : ∀ᵐ x ∂Pstd, ∀ c : ℝ, toH (fun i => observe x i + c) =
    harmonicDistribution x + c • oneImage := by
  filter_upwards [regularSample_ae,center_reader.choose_spec.2] with x hx hj c
  rw [toH,recenter_read hx,hj,regular_read hx,rays_zero,hx.2.2.2,zero_add]

theorem field_support :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ x ∂Pstd, observe x ∈ S) ∧
      ∀ v : Ω, recenter v ∈ S → ∃ y, regularSample y ∧ observe y = recenter v ∧
        toH v = harmonicDistribution y + v 0 • oneImage := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (regularSample_ae.and center_reader.choose_spec.2))
  obtain ⟨S,hs,hsub,hfull⟩ := graph_part observe_meas hm.compl
    (measure_eq_zero_iff_ae_notMem.mp hz)
  refine ⟨S,hs,hfull,?_⟩
  intro v hv
  obtain ⟨y,hy,hyv⟩ := hsub hv
  have h : regularSample y ∧ center_reader.choose (observe y) = harmonicDistribution y :=
    by_contra fun hn => hy (hN hn)
  exact ⟨y,h.1,hyv,by rw [toH,← hyv,h.2]⟩

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmSobolev -/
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
local instance bCountPalmSobolev : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmSobolev : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmSobolev : Nonempty B := ⟨unitMark⟩
local instance probPalmSobolev : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! Measurable radial length on the project's harmonic Sobolev component. -/
open InnerProductSpace

theorem charge_pos {a : ℝ} (ha : 0 < a) : 0 < boundaryCharge a := by
  unfold boundaryCharge
  positivity

def probeH (b : ℝ) (h : H0) (i : ℕ) :=
  pointValue ⟨rays i,mem_ball_zero_iff.mpr (rays_lt i)⟩ (b • h)

theorem probeH_meas (b : ℝ) : Measurable (probeH b) :=
  measurable_pi_lambda _ fun _ => (measurable_pointValue _).comp
    (measurable_const.smul measurable_id')

theorem constant_represents {x : Ω} (hx : regularSample x) (c : ℝ) :
    Represents (harmonicDistribution x + c • oneImage) (fun z => field x z + c) := by
  intro f
  have hc : ContinuousOn (field x) D :=
    fun z hz => (hx.2.2.1 z hz).1.continuousAt.continuousWithinAt
  rw [map_add,map_smul,oneImage,read_plane,hx.2.1]
  simp only [one_mul,smul_eq_mul,add_mul]
  rw [integral_add (test_integrable hc f) (test_integrable (continuousOn_const (c := c)) f),
    integral_const_mul]

theorem probe_common {b : ℝ} (hb : 0 < b) :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ, probeH b (common b c x) = fun i => observe x i + b*c := by
  filter_upwards [regularSample_ae,harmonicDistribution_ae] with x hx he c
  have hc : ContinuousOn (field x) D :=
    fun z hz => (hx.2.2.1 z hz).1.continuousAt.continuousWithinAt
  funext i
  rw [probeH,common,← he,smul_add,smul_smul,mul_one_div_cancel hb.ne',one_smul,smul_smul,
    pointValue_eq (constant_represents hx _) (hc.add continuousOn_const),regular_read hx]

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def radialJ (h : H0) := pack (lengthOf ha hb (probeH (boundaryCharge a) h))

theorem radialJ_meas : Measurable (radialJ ha hb) :=
  pack_meas.comp ((lengthOf_meas ha hb).comp (probeH_meas _))

theorem radialJ_common :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ,
      length (radialJ ha hb (common (boundaryCharge a) c x)) =
        stretch a (boundaryCharge a*c) • (sub_limit ha hb x : Measure B) := by
  filter_upwards [probe_common (charge_pos ha),lengthOf_exact ha hb] with x hp hl c
  rw [radialJ,hp]
  have he : lengthOf ha hb (fun i => observe x i + boundaryCharge a*c) =
      stretch a (boundaryCharge a*c) • (sub_limit ha hb x : Measure B) := hl _
  rw [he]
  haveI : IsFiniteMeasure (stretch a (boundaryCharge a*c) • (sub_limit ha hb x : Measure B)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact pack_length _

theorem radialJ_shift : ShiftLaw (boundaryCharge a) (a*boundaryCharge a/2) (radialJ ha hb) := by
  intro c
  rw [TwoCharge.standard_source]
  filter_upwards [radialJ_common ha hb] with x hx
  apply length_injective
  rw [length_dilate,hx,hx,mul_zero,stretch,stretch,mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_smul]
  have he : a/2 * (boundaryCharge a*c) = a*boundaryCharge a/2 * c := by ring
  rw [he,← ENNReal.ofReal_coe_nnreal]
  rfl

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLocalSampling -/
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
local instance bCountPalmLocalSampling : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLocalSampling : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLocalSampling : Nonempty B := ⟨unitMark⟩
local instance probPalmLocalSampling : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! Reading the normalized three point experiment in the local disk state. -/
def fromReadings (b : ℝ) (p : R) : Pair :=
  (localCode ((1/b) • toH p.1),pack p.2)

def liftState (b : ℝ) (F : State → ℝ≥0∞) (p : Triple × R) := F (fromReadings b p.2,p.1)

theorem fromReadings_meas (b : ℝ) : Measurable (fromReadings b) :=
  (measurable_localCode.comp (measurable_const.smul (toH_meas.comp measurable_fst))).prodMk
    (pack_meas.comp measurable_snd)

theorem liftState_meas (b : ℝ) {F : State → ℝ≥0∞} (hF : Measurable F) :
    Measurable (liftState b F) :=
  hF.comp (((fromReadings_meas b).comp measurable_snd).prodMk measurable_fst)

theorem sample_local (b : ℝ) (t : Triple) (p : R) [IsFiniteMeasure p.2] (hp : p.2 univ ≠ 0)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    sampleAt t p (liftState b F) = markTest t F (fromReadings b p) := by
  have hn : finite (pack p.2) ≠ 0 := by
    intro h
    apply hp
    rw [← pack_length p.2,length_mass,h]
    rfl
  let μ := DiskDet.Boundary.unitPerimeter p.2
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [DiskDet.Boundary.unitPerimeter,Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  have he : iid (fromReadings b p).2 = μ.prod (μ.prod μ) := by
    change iid (pack p.2) = _
    rw [iid_normalized hn,pack_length]
    rfl
  let f := fun w : Points => F (fromReadings b p,cyclic t w)
  have hf : Measurable f := hF.comp (measurable_const.prodMk (cyclic_meas t))
  rw [markTest,he,lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro w
  exact (lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable).symm

variable {a : ℝ} (ha : 0 < a) (hb : a < 2)
theorem read_common :
    ∀ᵐ x ∂Pstd, ∀ c : ℝ, fromReadings (boundaryCharge a) (move a c (record ha hb x)) =
      (localCode (common (boundaryCharge a) (c/boundaryCharge a) x),
        radialJ ha hb (common (boundaryCharge a) (c/boundaryCharge a) x)) := by
  filter_upwards [toH_plain,harmonicDistribution_ae,radialJ_common ha hb] with x hx he hl c
  apply Prod.ext
  · change localCode ((1/boundaryCharge a) • toH (fun i => observe x i + c)) = _
    rw [hx,he,smul_add,smul_smul,one_div,inv_mul_eq_div,← one_div]
    rfl
  · apply length_injective
    haveI : IsFiniteMeasure (move a c (record ha hb x)).2 :=
      ⟨by
        change (stretch a c • (sub_limit ha hb x : Measure B)) univ < ∞
        rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    change length (pack (move a c (record ha hb x)).2) = length (radialJ ha hb _)
    rw [pack_length,hl,mul_div_cancel₀ _ (charge_pos ha).ne']
    rfl

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmLeftLaw -/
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
local instance bCountPalmLeftLaw : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmLeftLaw : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmLeftLaw : Nonempty B := ⟨unitMark⟩
local instance probPalmLeftLaw : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! Exact zero-mode Jacobian from the Palm source to the project's leftLaw. -/
open TwoCharge FullField
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def commonTest (t : Triple) (F : State → ℝ≥0∞) (p : Ω × ℝ) :=
  let y := common (boundaryCharge a) p.2 p.1
  markTest t F (localCode y,radialJ ha hb y)

theorem commonTest_meas (t : Triple) {F : State → ℝ≥0∞} (hf : Measurable F) :
    Measurable (commonTest ha hb t F) := by
  have hm : Measurable (fun p : Ω × ℝ => common (boundaryCharge a) p.2 p.1) :=
    (measurable_const.smul ((Readout.measurable_field id harmonicImage).comp measurable_fst)).add
      (measurable_snd.smul measurable_const)
  exact (markTest_meas t hf).comp
    ((measurable_localCode.comp hm).prodMk ((radialJ_meas ha hb).comp hm))

theorem left_common (t : Triple) {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂leftLaw t (boundaryCharge a) (radialJ_meas ha hb)) =
      ∫⁻ c, ∫⁻ x, commonTest ha hb t F (x,c) ∂Pstd ∂constantLaw (boundaryCharge a) := by
  rw [left_integral t _ _ hf]
  apply lintegral_congr
  intro c
  rw [orderedLocal_test t _ hf,slice_common (charge_pos ha),standard_source]
  have hm : Measurable (fun x : DiskPair => markTest t F (localCode x.1,x.2)) :=
    (markTest_meas t hf).comp ((measurable_localCode.comp measurable_fst).prodMk measurable_snd)
  exact lintegral_map hm ((record_measurable (radialJ_meas ha hb)).comp (common_meas _ _))

theorem sampling_common (t : Triple) {F : State → ℝ≥0∞} (hf : Measurable F) :
    ∀ᵐ x ∂Pstd, sampling a t (record ha hb x) (liftState (boundaryCharge a) F) =
      ENNReal.ofReal (boundaryCharge a) *
        ∫⁻ u, commonTest ha hb t F (x,u) ∂constantLaw (boundaryCharge a) := by
  filter_upwards [read_common ha hb,sub_positive_open ha hb isOpen_univ univ_nonempty]
    with x hx hp
  have hm : Measurable (fun u => commonTest ha hb t F (x,u)) :=
    (commonTest_meas ha hb t hf).comp measurable_prodMk_left
  have hd : Measurable (fun c : ℝ => c / boundaryCharge a) := by fun_prop
  have h := lintegral_map (μ := constantMeasure (boundaryCharge a)) hm hd
  rw [HalfPlane.constant_scale (charge_pos ha),lintegral_smul_measure,smul_eq_mul,
    constantMeasure,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (show Measurable (fun c => commonTest ha hb t F (x,c / boundaryCharge a)) from hm.comp hd)] at h
  rw [h]
  apply lintegral_congr
  intro c
  haveI : IsFiniteMeasure (move a c (record ha hb x)).2 :=
    ⟨by
      change (stretch a c • (sub_limit ha hb x : Measure B)) univ < ∞
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hn : (move a c (record ha hb x)).2 univ ≠ 0 :=
    mul_ne_zero (show stretch a c ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') hp.ne'
  rw [Pi.mul_apply,sample_local _ t _ hn hf,hx]
  rfl

theorem left_sampling (t : Triple) {F : State → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, sampling a t (record ha hb x) (liftState (boundaryCharge a) F) ∂Pstd) =
      ENNReal.ofReal (boundaryCharge a) *
        ∫⁻ z, F z ∂leftLaw t (boundaryCharge a) (radialJ_meas ha hb) := by
  rw [lintegral_congr_ae (sampling_common ha hb t hf),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    left_common ha hb t hf]
  apply congrArg (ENNReal.ofReal (boundaryCharge a) * ·)
  apply lintegral_lintegral_swap
  exact (commonTest_meas ha hb t hf).aemeasurable

end DiskDet.TripleAction.Palm

end
end

/-! ## PalmChartSupport -/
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
local instance bCountPalmChartSupport : SecondCountableTopology B :=
  (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ => ‖z‖ = 1)).secondCountableTopology
local instance compactPalmChartSupport : CompactSpace B := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
local instance pointPalmChartSupport : Nonempty B := ⟨unitMark⟩
local instance probPalmChartSupport : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance

open Sobolev PerimeterDraw ModeChange CriticalLocalization
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel

/-! Transfer support from the original field to re-embedded samples,
without assuming that the coordinate change preserves a null set pointwise. -/
variable {a : ℝ} (ha : 0 < a) (hb : a < 2)

def lengthLaw (a C : ℝ) := perimeterLaw C (1 + 2 * boundaryCharge a / a)

def radialConstant := (probability_radial ha hb target).choose
theorem radialConstant_pos : 0 < radialConstant ha hb :=
  (probability_radial ha hb target).choose_spec.1

theorem placed_support {S : Set Ω} (hs : MeasurableSet S)
    (hp : ∀ᵐ x ∂Pstd, observe x ∈ S) :
    ∀ᵐ L ∂lengthLaw a (radialConstant ha hb), ∀ᵐ g ∂imageHaar target,
      ∀ᵐ x ∂sub_tilt ha hb, recenter (placed ha hb g x L).1 ∈ S := by
  let bad := fun v : Ω => Sᶜ.indicator (fun _ => (1:ℝ≥0∞)) (recenter v)
  have hm : Measurable recenter :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0)
  have hb' : Measurable bad := (measurable_const.indicator hs.compl).comp hm
  let F := fun p : Triple × R => bad p.2.1
  have hf : Measurable F := hb'.comp measurable_snd.fst
  have hz : (∫⁻ x, sampling a target (record ha hb x) F ∂Pstd) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [regularSample_ae,hp] with x hx h
    have he (c : ℝ) (g : Triple) : F (g,move a c (record ha hb x)) = 0 := by
      change bad (fun i => observe x i + c) = 0
      simp [bad,recenter_read hx,h]
    simp only [sampling,sampleAt,he,lintegral_zero,mul_zero,Pi.zero_apply]
  rw [(probability_radial ha hb target).choose_spec.2 F hf] at hz
  haveI := sub_tilt_probability ha hb
  let f := fun p : (ℝ × Triple) × Ω => bad (placed ha hb p.1.2 p.2 p.1.1).1
  have hM : Measurable f := by
    have h₀ : Measurable (fun p : (ℝ × Triple) × Ω => ((p.1.2,p.1.1),p.2)) :=
      (measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd
    have h₁ := hb'.comp (measurable_fst.comp ((embedded_joint_meas ha hb).comp h₀))
    simp only [Function.comp_def] at h₁
    exact h₁
  have h₁ : Measurable (fun L : ℝ => ∫⁻ g, ∫⁻ x, f ((L,g),x)
      ∂sub_tilt ha hb ∂imageHaar target) := hM.lintegral_prod_right'.lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff h₁).mp hz] with L hL
  have h₂ : Measurable (fun g => ∫⁻ x, f ((L,g),x) ∂sub_tilt ha hb) :=
    hM.lintegral_prod_right'.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff h₂).mp hL] with g hg
  have h₃ : Measurable (fun x => f ((L,g),x)) := hM.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff h₃).mp hg] with x hx
  change bad (placed ha hb g x L).1 = 0 at hx
  by_contra hn
  simp [bad,hn] at hx

end DiskDet.TripleAction.Palm

end
end
