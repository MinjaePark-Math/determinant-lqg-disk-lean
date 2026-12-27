import DiskDet.StripField

/-! # A canonical finite test of the strip embedding

Pin the boundary average of the recovered harmonic part to zero.
Integrating on a bounded interval of this average, with its own
exponential mass divided out, inverts restoration of the constant.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

def pin (A : SmoothBasis) (a : ℝ) (z : Pair) :=
  localRead average (residualPair A (boundaryCharge a) z).1

theorem pin_meas (A : SmoothBasis) (a : ℝ) : Measurable (pin A a) :=
  (localRead average).continuous.measurable.comp (residualPair_meas A _).fst

theorem pin_flow (A : SmoothBasis) (a u : ℝ) (z : Pair) :
    pin A a (flow a u z) = pin A a z + u := by
  let q := boundaryCharge a
  have he : bulkCode A q (z.1 + u • localCode oneImage) = bulkCode A q z.1 := by
    funext i
    have hh := (localHarmonic_iff _).mp ((localHarmonic_code _).mpr weakHarmonic_one) (A.e i)
    rw [bulkCode,bulkCode,map_add,map_smul,hh,smul_zero,add_zero]
  have ho : readTest average oneImage = 1 := (Sobolev.probes A.e A.ortho).constant_c
  unfold q at he
  simp only [pin,flow,residualPair,he,map_sub,map_add,map_smul,localRead_code,ho,
    smul_eq_mul,mul_one]
  ring

def origin (A : SmoothBasis) (a : ℝ) (x : Sample) (g : Triple) :=
  pin A a (seen a x g 0)

theorem base_zero (A : SmoothBasis) (a : ℝ) (x : Sample) (g : Triple) :
    pin A a (base a x g (origin A a x g)) = 0 := by
  rw [base,origin,pin_flow,add_neg_cancel]

theorem free_zero (A : SmoothBasis) {a : ℝ} (ha : 0 < a)
    {J : H0 → Perimeter} (hJ : Measurable J) :
    ∀ᵐ z ∂(free A a hJ).toMeasure, pin A a z = 0 := by
  let q := boundaryCharge a
  have hq : 0 < q := charge_positive ha
  have hc : ∀ᵐ y ∂source 1, localRead average (localCode (common q 0 y)) = 0 := by
    have ht : MeasurePreserving (Readout.scale (1/q)) (source 1) (source q) :=
      ⟨by unfold Readout.scale; fun_prop,full_transport_law one_pos hq⟩
    filter_upwards [ht.quasiMeasurePreserving.ae (shifted_center hq 0),common_ae q 0] with y hy he
    rw [← he]
    exact hy
  let G := (gaussianLaw A.e).toMeasure
  have he : (free A a hJ).toMeasure = ((source 1).prod G).map
      (addBulk q ∘ Prod.map (initial a J) id) := by
    have hm := Measure.map_prod_map (source 1) G (initial_meas a hJ) measurable_id
    rw [Measure.map_id] at hm
    change (((source 1).map (initial a J)).prod G).map (addBulk q) = _
    rw [hm,Measure.map_map (addBulk_meas q) ((initial_meas a hJ).prodMap measurable_id)]
  have hm := (addBulk_meas q).comp ((initial_meas a hJ).prodMap measurable_id)
  have hs := measurableSet_eq_fun (pin_meas A a) (measurable_const (a := (0:ℝ)))
  rw [he]
  apply (ae_map_iff hm.aemeasurable hs).mpr
  apply (Measure.ae_prod_iff_ae_ae (hm hs)).mpr
  filter_upwards [weakHarmonic_series one_pos,hc] with y hy hcy
  have hh : LocalHarmonic (initial a J y).1 :=
    (localHarmonic_code _).mpr ((hy.smul _).add (weakHarmonic_one.smul _))
  filter_upwards [remove_bulk A hq hh] with w hw
  change localRead average (residualPair A q (addBulk q (initial a J y,w))).1 = 0
  rw [hw]
  exact hcy

def windowMass (a : ℝ) := constantLaw (boundaryCharge a) (Icc (-1) 1)

theorem window_nonzero (a : ℝ) : windowMass a ≠ 0 := by
  have hv : (volume : Measure ℝ) ≪ constantLaw (boundaryCharge a) :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  intro h
  have he : volume (Icc (-1:ℝ) 1) = 0 := hv h
  rw [Real.volume_Icc] at he
  norm_num at he

def localTest (A : SmoothBasis) (a : ℝ) (F : Pair → ℝ≥0∞) (z : Pair) :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (windowMass a)⁻¹) (pin A a z) *
    F (flow a (-pin A a z) z)

theorem localTest_meas (A : SmoothBasis) (a : ℝ) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    Measurable (localTest A a F) := by
  have hw : Measurable ((Icc (-1:ℝ) 1).indicator (fun _ => (windowMass a)⁻¹)) :=
    measurable_const.indicator measurableSet_Icc
  have hv := (hF.comp (flow_meas a)).comp (measurable_id'.prodMk (pin_meas A a).neg)
  have he := (hw.comp (pin_meas A a)).mul hv
  simp only [Function.comp_def] at he
  exact he

theorem flow_zero (a : ℝ) (z : Pair) : flow a 0 z = z := by
  refine Prod.ext ?_ ?_
  · simp only [flow,zero_smul,add_zero]
  · have he : multiplier (a * boundaryCharge a / 2) 0 = 1 := by
      apply NNReal.eq
      simp [multiplier]
    simp only [flow,he,dilate,one_smul]

theorem recover_test (A : SmoothBasis) (a : ℝ) {z : Pair} (hz : pin A a z = 0)
    (F : Pair → ℝ≥0∞) :
    integralAt a (localTest A a F) z = F z := by
  unfold integralAt
  simp only [localTest,pin_flow,hz,zero_add,flow_add,neg_add_cancel,flow_zero]
  rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc,setLIntegral_const]
  exact (congrArg (· * F z) (ENNReal.inv_mul_cancel (window_nonzero a)
    (constant_finite (boundaryCharge a) 1).ne)).trans (one_mul _)

theorem centered_iff (A : SmoothBasis) {a D : ℝ} {P : ProbabilityMeasure Sample}
    (ha : 0 < a) (hp : ∀ᵐ x ∂P.toMeasure, 0 < x.1)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (hs : ShiftLaw (boundaryCharge a) (a * boundaryCharge a / 2) J) :
    RawEmbedding a D P (fullMeasure A a J) ↔
      CenteredIdentity A a D P (origin A a) hJ := by
  refine ⟨fun he F hF => ?_,raw_of_centered ha hp hs⟩
  have ht := localTest_meas A a hF
  have hh := he _ ht
  rw [free_integral A ha hJ hs ht,remove_constant ha hp (origin A a) ht] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · exact lintegral_congr_ae ((free_zero A ha hJ).mono fun _ hz => (recover_test A a hz F).symm)
  · apply congrArg (ENNReal.ofReal D * ·)
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro g
    rw [recover_test A a (base_zero A a x g)]

theorem seen_zero_meas (a : ℝ) :
    Measurable (fun z : Sample × Triple => seen a z.1 z.2 0) := by
  have hv : Measurable (fun z : Sample × Triple => asPerimeter z.1.2.2) :=
    (show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      measurable_fst.snd.snd
  have hm : Measurable (fun z : Sample × Triple =>
      shifted a 0 (stripLength z.1.1 a 0) z.1) := by
    unfold shifted
    apply Measurable.prodMk
    · fun_prop
    · exact dilation_cont.measurable.comp ((show Measurable (fun z : Sample × Triple =>
        (stripLength z.1.1 a 0).toNNReal) by unfold stripLength; fun_prop).prodMk hv)
  have hh := (view_meas target (fieldView_meas (weyl_meas target))).comp
    (hm.prodMk measurable_snd)
  simp only [Function.comp_def,Function.uncurry] at hh
  exact hh

theorem centered_meas (A : SmoothBasis) (a : ℝ) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : Sample × Triple =>
      jacobian a z.1 (origin A a z.1 z.2) * F (base a z.1 z.2 (origin A a z.1 z.2))) := by
  have hm : Measurable (fun z : Sample × Triple => origin A a z.1 z.2) :=
    (pin_meas A a).comp (seen_zero_meas a)
  have hb := (flow_meas a).comp ((seen_zero_meas a).prodMk hm.neg)
  have hj : Measurable (fun z : Sample × Triple => jacobian a z.1 (origin A a z.1 z.2)) :=
    (measurable_fst.fst.pow_const (-(2:ℝ))).ennreal_ofReal.mul
      (measurable_const.mul (measurable_const.mul hm).exp.ennreal_ofReal)
  exact hj.mul (hF.comp hb)

theorem jacobian_pos {a : ℝ} (ha : 0 < a) {x : Sample} (hx : 0 < x.1) (m : ℝ) :
    0 < jacobian a x m :=
  pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hx _)).ne'
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (charge_positive ha)).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'))

theorem comparison_iff (A : SmoothBasis) {a D : ℝ} {P : ProbabilityMeasure Sample}
    (ha : 0 < a) (hp : ∀ᵐ x ∂P.toMeasure, 0 < x.1)
    {J : H0 → Perimeter} (hJ : Measurable J)
    (hs : ShiftLaw (boundaryCharge a) (a * boundaryCharge a / 2) J) :
    RawEmbedding a D P (fullMeasure A a J) ↔
      FieldIdentity A a D P (origin A a) ∧ LengthAgreement A a P (origin A a) J := by
  rw [centered_iff A ha hp hJ hs]
  refine ⟨fun he => ⟨?_,?_⟩,fun h => joint_of_field hJ h.1 h.2⟩
  · intro f hf
    rw [← free_field A a hJ,lintegral_map hf measurable_fst]
    exact he _ (hf.comp measurable_fst)
  · letI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
    let S := {z : Pair | decode A J z.1 = z.2}ᶜ
    have hS : MeasurableSet S := (isClosed_diagonal.measurableSet.preimage
      (((decode_meas A hJ).comp measurable_fst).prodMk measurable_snd)).compl
    have hd : ENNReal.ofReal D ≠ 0 := by
      intro hd
      have hc := he (fun _ => 1) measurable_const
      simp [hd] at hc
    let F := S.indicator (fun _ => (1:ℝ≥0∞))
    have hf : Measurable F := measurable_const.indicator hS
    have hz : centeredIntegral a P (origin A a) F = 0 := by
      have hu := (he _ hf).symm
      have hZ : (free A a hJ).toMeasure S = 0 := free_graph A a hJ
      unfold F at hu
      rw [lintegral_indicator hS,setLIntegral_const,hZ,mul_zero] at hu
      exact (mul_eq_zero.mp hu).resolve_left hd
    let T := fun z : Sample × Triple => jacobian a z.1 (origin A a z.1 z.2) *
      F (base a z.1 z.2 (origin A a z.1 z.2))
    have ht : Measurable T := centered_meas A a hf
    have hu : Measurable (fun x => ∫⁻ g, T (x,g) ∂imageHaar target) :=
      ht.lintegral_prod_right'
    filter_upwards [(lintegral_eq_zero_iff hu).mp hz,hp] with x hx hpx
    have hg : Measurable (fun g => T (x,g)) :=
      ht.comp (show Measurable (Prod.mk x : Triple → _) from measurable_prodMk_left)
    filter_upwards [(lintegral_eq_zero_iff hg).mp hx] with g h
    by_contra hn
    have hmem : base a x g (origin A a x g) ∈ S := hn
    change T (x,g) = 0 at h
    dsimp only [T,F] at h
    rw [indicator_of_mem hmem,mul_one] at h
    exact (jacobian_pos ha hpx _).ne' h

end DiskDet.TripleAction.Strip
