import DiskDet.SpectralFamily

/-! # Harmonic recovery from the marked uniform law

The Gaussian shift identity only holds almost surely for each fixed
constant. Centering the input of the decoder first makes its scaling
identity pointwise. We can then choose one Haar representative and use it
simultaneously for all lengths.
-/
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Palm.MarkLimit.Block
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open SequenceLaw TwoCharge UniformEmbedding
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000
local instance : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))

namespace HarmonicDecoder

def extend (s : ℝ) (J : H0 → Perimeter) (w : LocalDual) : Perimeter :=
  dilate (multiplier s (localRead average w))
    (J ((measurable_localCode.measurableEmbedding localCode_injective).invFun (removeAverage w)))

variable {b s : ℝ} {J : H0 → Perimeter}

theorem extend_meas (s : ℝ) (hJ : Measurable J) : Measurable (extend s J) := by
  have hm : Continuous (fun w => multiplier s (localRead average w)) := by
    unfold multiplier
    fun_prop
  have hr : Continuous removeAverage := by unfold removeAverage; fun_prop
  exact dilation_cont.measurable.comp (hm.measurable.prodMk (hJ.comp
    ((measurable_localCode.measurableEmbedding localCode_injective).measurable_invFun.comp
      hr.measurable)))

theorem extend_shift (s : ℝ) (J : H0 → Perimeter) (w : LocalDual) (c : ℝ) :
    extend s J (w + c • localCode oneImage) = dilate (multiplier s c) (extend s J w) := by
  obtain ⟨A⟩ := has_smooth_basis
  have ho : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  have he : localRead average (w + c • localCode oneImage) = localRead average w + c := by
    rw [map_add,map_smul,localRead_code,ho,smul_eq_mul,mul_one]
  have hr : removeAverage (w + c • localCode oneImage) = removeAverage w := by
    rw [removeAverage,he,add_smul,add_sub_add_right_eq_sub,removeAverage]
  have hm (r : ℝ) : multiplier s (r+c) = multiplier s c * multiplier s r := by
    apply Subtype.ext
    change Real.exp (s*(r+c)) = Real.exp (s*c) * Real.exp (s*r)
    rw [add_comm,mul_add,Real.exp_add]
  rw [extend,he,hr,hm,extend]
  simp only [dilate,smul_smul]

private theorem eq_meas {X : Type*} [MeasurableSpace X] {f g : X → Perimeter}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  isClosed_diagonal.measurableSet.preimage (hf.prodMk hg)

theorem free_graph (t : Triple) (hb : 0 < b) (hJ : Measurable J)
    (hs : ShiftLaw b s J) :
    ∀ᵐ z ∂leftLaw t b hJ, extend s J z.1.1 = z.1.2 := by
  let E := extend s J
  have hm : Measurable E := extend_meas s hJ
  have hr : ∀ᵐ x ∂(leftLaw t b hJ).map Prod.fst, E x.1 = x.2 := by
    rw [left_marginal]
    apply (ae_map_iff (readPair_meas hJ).aemeasurable
      (eq_meas (hm.comp measurable_fst) measurable_snd)).mpr
    apply (Measure.ae_prod_iff_ae_ae (eq_meas
      (hm.comp (readPair_meas hJ).fst) (readPair_meas hJ).snd)).mpr
    refine ae_of_all _ fun c => ?_
    have hmu : Measurable (shifted c) := (Readout.measurable_field id harmonicImage).add measurable_const
    have hfree : ∀ᵐ h ∂(SequenceLaw.source b).map (shifted c), E (localCode h) = J h := by
      rw [CriticalLocalization.shifted_law hb]
      apply (ae_map_iff (common_meas b c).aemeasurable
        (eq_meas (hm.comp measurable_localCode) hJ)).mpr
      have hzero : ∀ᵐ h ∂(SequenceLaw.source 1).map (common b c), localRead average (localCode h) = c := by
        rw [← CriticalLocalization.shifted_law hb]
        exact (ae_map_iff hmu.aemeasurable (measurableSet_eq_fun
          ((localRead average).continuous.measurable.comp measurable_localCode)
          measurable_const)).mpr (shifted_center hb c)
      filter_upwards [ae_of_ae_map (common_meas b c).aemeasurable hzero,hs c] with x hx hxc
      have hd : removeAverage (localCode (common b c x)) = localCode (common b 0 x) := by
        rw [removeAverage,hx]
        simp only [common,map_add,map_smul,add_sub_cancel_right,zero_smul,add_zero]
      change extend s J (localCode (common b c x)) = J (common b c x)
      rw [extend,hx,hd,(measurable_localCode.measurableEmbedding localCode_injective).leftInverse_invFun,hxc]
    exact ae_of_ae_map hmu.aemeasurable hfree
  exact ae_of_ae_map measurable_fst.aemeasurable hr

def inChart (t g : Triple) (s : ℝ) (J : H0 → Perimeter) (w : LocalDual) : Perimeter :=
  TripleAction.push t g (extend s J (weyl t (w,g)))

theorem inChart_meas (t g : Triple) (s : ℝ) (hJ : Measurable J) :
    Measurable (inChart t g s J) := by
  have h : Continuous (fun x : Perimeter => TripleAction.push t g x) :=
    push_cont continuous_const continuous_const continuous_id
  exact h.measurable.comp ((extend_meas s hJ).comp (weyl_cont t g).measurable)

theorem inChart_shift (t g : Triple) (s : ℝ) (J : H0 → Perimeter) (w : LocalDual) (c : ℝ) :
    inChart t g s J (w + c • localCode oneImage) =
      dilate (multiplier s c) (inChart t g s J w) := by
  rw [inChart,weyl_constants t w g c,extend_shift,push_dilate,inChart]

theorem choose_chart (t : Triple) (A : SmoothBasis) {β C : ℝ} (hb : 0 < β)
    {ν : ProbabilityMeasure Chart} (hh : ∀ᵐ z ∂ν.toMeasure, LocalHarmonic z.1)
    (hJ : Measurable J) (hs : ShiftLaw (boundaryCharge β) s J)
    (h : MarkedFormula t β C ν J) :
    ∃ (L : ℝ) (g : Triple), 0 < L ∧ ∀ᵐ z ∂ν.toMeasure,
      inChart t g s J (putLength L (coefficients β L,z)).1 =
        (putLength L (coefficients β L,z)).2 := by
  have he := marked_harmonic_records t A hb hh hJ h
  let m := (perimeterLaw C (2 + 4/β^2)).prod (imageHaar t)
  haveI : NeZero m := by
    constructor
    intro hm
    haveI := left_nonzero t (charge_positive hb) hJ
    apply NeZero.ne (leftLaw t (boundaryCharge β) hJ)
    rw [he,records,show (perimeterLaw C (2 + 4/β^2)).prod (imageHaar t) = 0 from hm,
      Measure.zero_prod,Measure.map_zero]
  have hp : ∀ᵐ u ∂m, 0 < u.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi))
  have hfree := free_graph t (charge_positive hb) hJ hs
  rw [he] at hfree
  have hr := ae_of_ae_map (TripleAction.record_meas t β).aemeasurable hfree
  obtain ⟨⟨L,g⟩,hl,hg⟩ := (hp.and (Measure.ae_ae_of_ae_prod hr)).exists
  refine ⟨L,g,hl,?_⟩
  filter_upwards [hg] with z hz
  change extend s J (weyl t ((putLength L (coefficients β L,z)).1,g)) =
      TripleAction.push g t (putLength L (coefficients β L,z)).2 at hz
  rw [inChart,hz,push_chain,push_id]

theorem inChart_perimeter (t g : Triple) {β L : ℝ} (hb : 0 < β) (hl : 0 < L)
    (J : H0 → Perimeter) (z : Chart) :
    let q := boundaryCharge β
    let s := ModeChange.speed q β
    inChart t g s J (putLength L (coefficients β L,z)).1 =
      dilate L.toNNReal (inChart t g s J ((1/q) • z.1)) := by
  let q := boundaryCharge β
  have hq : 0 < q := charge_positive hb
  let s := ModeChange.speed q β
  have ha : multiplier s ((1/q)*(2/β * Real.log L)) = L.toNNReal := by
    apply Subtype.ext
    change Real.exp (s * ((1/q)*(2/β * Real.log L))) = (L.toNNReal : ℝ)
    rw [Real.coe_toNNReal L hl.le]
    refine Eq.trans ?_ (Real.exp_log hl)
    congr 1
    unfold s ModeChange.speed
    field_simp
  change inChart t g s J ((1/q) • (z.1 + (2/β * Real.log L) • localCode oneImage)) = _
  rw [smul_add,smul_smul,inChart_shift,ha]

theorem cancel_dilate {L : ℝ≥0} (hl : 0 < L) {u v : Perimeter}
    (he : dilate L u = dilate L v) : u = v := by
  have h := congrArg (dilate L⁻¹) he
  simpa only [dilate,smul_smul,inv_mul_cancel₀ hl.ne',one_smul] using h

end HarmonicDecoder

open HarmonicDecoder

theorem lengthFamily_shift (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) :
    ShiftLaw (boundaryCharge a) (ModeChange.speed (boundaryCharge a) a) (lengthFamily A ha) := by
  rcases ha.2.eq_or_lt with h|h
  · subst a
    rw [lengthFamily,dif_neg (lt_irrefl _),show boundaryCharge 2 = 2 by norm_num [boundaryCharge],
      show ModeChange.speed 2 2 = 2 by norm_num [ModeChange.speed]]
    exact criticalJ_shift A
  rw [lengthFamily,dif_pos h]
  exact radialJ_shift ha.1 h

/-- Proposition 4.11 for the radial disk family. The same measurable map
works for all perimeters on one set of probability one. -/
theorem family_harmonic_readout (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) :
    ∃ R : LocalDual → Perimeter, Measurable R ∧
      ∀ᵐ z ∂(unitFamily A ha).toMeasure, ∀ L : ℝ, 0 < L →
        let x := putLength L (coefficients a L,z)
        R (removeAverage x.1) =
          dilate (multiplier (ModeChange.speed (boundaryCharge a) a) (-(localRead average x.1))) x.2 := by
  obtain ⟨K,g,hK,hg⟩ := choose_chart target A ha.1 (family_harmonic A ha)
    (lengthFamily_meas A ha) (lengthFamily_shift A ha) (family_law A ha).1
  let s := ModeChange.speed (boundaryCharge a) a
  refine ⟨inChart target g s (lengthFamily A ha),inChart_meas _ _ _ (lengthFamily_meas A ha),?_⟩
  filter_upwards [hg] with z hz L hL
  rw [inChart_perimeter target g ha.1 hK] at hz
  have hunit := cancel_dilate (Real.toNNReal_pos.mpr hK) hz
  let v := (putLength L (coefficients a L,z)).1
  have hv : removeAverage v = v + (-(localRead average v)) • localCode oneImage := by
    rw [removeAverage,sub_eq_add_neg]
    exact congrArg (v + ·) (_root_.neg_smul (localRead average v) (localCode oneImage)).symm
  dsimp only
  rw [hv,inChart_shift]
  unfold v s
  rw [inChart_perimeter target g ha.1 hL,hunit]
  rfl

end DiskDet.TripleAction.Palm.MarkLimit.Block
