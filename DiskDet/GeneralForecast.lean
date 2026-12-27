import DiskDet.EndpointForecast

/-! # Forecasting a disk from arbitrary measurable target readouts

Both charges may be critical. The field and the normalized measure are
predicted on the target probability space from its finite harmonic modes.
Only the joint law of the two readouts has to be identified.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change ThreePoint Forecast ModeChange ModeChange.TranslationTail
open TripleAction.Palm TripleAction.Palm.MarkLimit.Block
open SequenceLaw RecoveredModes
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
    (hb : b ∈ Ioc (0:ℝ) 2) (hp : 0 < p) (hq : 0 < q) (L K : ℝ≥0)

def familyMarginal := (familyModes A hb).toMeasure.map Prod.fst

instance : IsProbabilityMeasure (familyMarginal A hb) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

variable (C : (ℕ → ℝ) → ℝ) {R : (ℕ → ℝ) → ProbabilityMeasure Boundary}
  (hR : Measurable R)

def familyAmend (m : ℕ) (v : Fin (2*m) → ℝ) (w : H0) : Output :=
  (w + predictC (familyMarginal A hb) C m v • oneImage,
    predictB (familyMarginal A hb) hR m v)

def familyPredict (i : ℕ × ℕ) : H0 → Output :=
  Function.uncurry (familyAmend A hb C hR i.2) ∘ fun w => ((extract A i.1 i.2 w).2,w)

variable {C} (hC : Measurable C)

theorem familyAmend_meas (m : ℕ) (hc : Measurable C) :
    Measurable (Function.uncurry (familyAmend A hb C hR m)) :=
  (measurable_snd.add (((predictC_meas _ hc m).comp measurable_fst).smul
    measurable_const)).prodMk ((predictB_meas (familyMarginal A hb) hR m).comp measurable_fst)

include hC in
theorem familyPredict_meas (i : ℕ × ℕ) : Measurable (familyPredict A hb C hR i) :=
  (familyAmend_meas A hb hR i.2 hC).comp
    ((measurable_extract A i.1 i.2).snd.prodMk measurable_id)

private def completeSample (C : (ℕ → ℝ) → ℝ) (R : (ℕ → ℝ) → ProbabilityMeasure Boundary)
    (z : Sample) : Output :=
  (centeredSample A z + C z.2.1 • oneImage,R z.2.1)

private theorem complete_meas (hc : Measurable C) (hr : Measurable R) :
    Measurable (completeSample A C R) :=
  ((measurable_centeredSample A).add ((hc.comp
    (measurable_fst.comp measurable_snd)).smul measurable_const)).prodMk
    (hr.comp (measurable_fst.comp measurable_snd))

private def partialSample (C : (ℕ → ℝ) → ℝ) (hR : Measurable R) (i : ℕ × ℕ) :
    Block i.1 (2*i.2) → Output :=
  Function.uncurry (familyAmend A hb C hR i.2) ∘
    fun v : Block i.1 (2*i.2) => (v.2,evalBlock A v)

private theorem partial_meas (i : ℕ × ℕ) (hc : Measurable C) :
    Measurable (partialSample A hb C hR i) :=
  (familyAmend_meas A hb hR i.2 hc).comp
    ((measurable_snd : Measurable (Prod.snd : Block i.1 (2*i.2) → _)).prodMk
      (measurable_evalBlock (n := i.1) (k := 2*i.2) A))

include hC hq in
private theorem family_target :
    ∀ᵐ y ∂sampleLaw q (familyModes A hb).toMeasure,
      Tendsto (fun i : ℕ × ℕ => partialSample A hb C hR i (head i.1 i.2 y)) atTop
        (𝓝 (completeSample A C R y)) := by
  have hmap : MeasurePreserving (fun y : Sample => y.2.1)
      (sampleLaw q (familyModes A hb).toMeasure) (familyMarginal A hb) := by
    refine ⟨measurable_fst.comp measurable_snd,?_⟩
    change Measure.map (Prod.fst ∘ Prod.snd) _ = _
    rw [← Measure.map_map measurable_fst measurable_snd,sampleLaw,Measure.map_snd_prod,
      measure_univ,one_smul]
    rfl
  have hblock := target_block A (family_data A hb hq)
  rw [show (parameters hq hb.1).q = q from rfl] at hblock
  filter_upwards [hblock,
    hmap.quasiMeasurePreserving.ae (predictC_limit (familyMarginal A hb) hC),
    hmap.quasiMeasurePreserving.ae (predictB_limit (familyMarginal A hb) hR)]
    with y hy hc hlen
  simp only [partialSample,Function.comp_apply,Function.uncurry,familyAmend,completeSample]
  exact (hy.add ((hc.comp snd_top).smul_const oneImage)).prodMk_nhds (hlen.comp snd_top)

private def amended (C : (ℕ → ℝ) → ℝ) (hR : Measurable R) (i : ℕ × ℕ) : Sample → Output :=
  Function.uncurry (familyAmend A hb C hR i.2) ∘ fun z : Sample =>
    ((head i.1 i.2 z).2,centeredSample A z)

private theorem amended_meas (hc : Measurable C) (i : ℕ × ℕ) : Measurable (amended A hb C hR i) :=
  (familyAmend_meas A hb hR i.2 hc).comp
    ((measurable_head i.1 i.2).snd.prodMk (measurable_centeredSample A))

include hC in
private theorem predict_limit :
    let d := family_data A ha hp
    let e := family_data A hb hq
    let U := ModeChange.tilted (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target)
    let Q := sampleLaw q (familyModes A hb).toMeasure
    ∃ laws : ℕ × ℕ → ProbabilityMeasure Output,
      (∀ i, (laws i).toMeasure = (U i).map (amended A hb C hR i)) ∧
      Tendsto laws atTop (𝓝 (ProjectionLimit.asProbability (Q.map (completeSample A C R))
        (Measure.isProbabilityMeasure_map (complete_meas A hC hR).aemeasurable))) := by
  intro d e U Q
  letI := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Boundary)
  letI hUE (i) : IsProbabilityMeasure (U i) := (match_blocks A d e i).1
  let V (i : ℕ × ℕ) := partialSample A hb C hR i ∘ head i.1 i.2
  have hv (i) : Measurable (V i) := (partial_meas A hb hR i hC).comp (measurable_head _ _)
  refine ⟨fun i => ProjectionLimit.asProbability ((U i).map (amended A hb C hR i))
    (Measure.isProbabilityMeasure_map (amended_meas A hb hR hC i).aemeasurable),fun _ => rfl,?_⟩
  apply ProjectionLimit.varying U Q (amended_meas A hb hR hC) (complete_meas A hC hR) hv hv
  · intro i
    unfold V
    rw [← Measure.map_map (partial_meas A hb hR i hC) (measurable_head _ _),
      ← Measure.map_map (partial_meas A hb hR i hC) (measurable_head _ _)]
    exact congrArg (Measure.map (partialSample A hb C hR i)) (match_blocks A d e i).2
  · intro r hr
    have he (i) (z : Sample) : dist (V i z) (amended A hb C hR i z) =
        dist (evalBlock A (head i.1 i.2 z)) (centeredSample A z) := by
      simp only [V,Function.comp_apply,partialSample,amended,Function.uncurry,familyAmend,Prod.dist_eq,
        dist_self,dist_add_right,max_eq_left dist_nonneg]
    simp_rw [he]
    exact source_error A d e r hr
  · exact WeakCompactness.tail Q hv (complete_meas A hC hR) (family_target A hb hq hR hC)

include hC in
private theorem predict_map (i : ℕ × ℕ) :
    let d := family_data A ha hp
    let e := family_data A hb hq
    (adjustedTilt A ha hb hp hq L i).map (familyPredict A hb C hR i ∘ diskRead A) =
      (ModeChange.tilted (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target) i).map
        (amended A hb C hR i) := by
  intro d e
  rw [← Measure.map_map (familyPredict_meas A hb hR hC i) (diskRead_meas A),
    adjusted_tilt_eq,Measure.map_map (diskRead_meas A) (translate_meas a),
    show diskRead A ∘ translateField a = diskRead A from center_translate A a,
    spectralTilt_eq,diskTilt_map]
  change (reweighted A energyDet (MobiusChart.second TripleAction.target) (parameters hp ha.1)
    (parameters hq hb.1) (familyModes A ha).toMeasure (familyModes A hb).toMeasure
    (4/a^2-2) (4/b^2-2) i).map _ = _
  rw [reweighted_eq A energyDet_formula d e,
    Measure.map_map (familyPredict_meas A hb hR hC i) (measurable_centeredSample A)]
  have hu : ModeChange.tilted (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target) i ≪
      sampleLaw p (familyModes A ha).toMeasure := withDensity_absolutelyContinuous _ _
  apply Measure.map_congr
  filter_upwards [hu.ae_le (extract_sample A d i.1 i.2)] with z hz
  simp only [Function.comp_apply] at hz
  simp only [Function.comp_apply,familyPredict,amended,hz]

/-- For any target exponent, the forecast converges once the actual target
pair has been identified with the scalar and length readouts. -/
theorem family_forecast (hc : Measurable C) (hr : Measurable R)
    (hid : ((sampleLaw q (familyModes A hb).toMeasure).map
      (fun z => (centeredSample A z + C z.2.1 • oneImage, R z.2.1))).map (giveLength K) =
        (diskPairLaw A hb q K).toMeasure) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map
        (translateField b ∘ (giveLength K ∘ familyPredict A hb C hr i) ∘ diskRead A)) ∧
      Tendsto laws atTop (𝓝 (qDisk A (adjustedFamily A hb) q b K)) := by
  obtain ⟨μ,he,ht⟩ := predict_limit A ha hb hp hq hr hc
  have htr : Continuous (translateField b) := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hf := htr.comp (giveLength_cont K)
  refine ⟨fun i => (μ i).map hf.measurable.aemeasurable,fun i => ?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,he i,← predict_map A ha hb hp hq L hr hc i,
      Measure.map_map hf.measurable ((familyPredict_meas A hb hr hc i).comp (diskRead_meas A))]
    rfl
  · let ν := ProjectionLimit.asProbability
      ((sampleLaw q (familyModes A hb).toMeasure).map (completeSample A C R))
      (Measure.isProbabilityMeasure_map (complete_meas A hc hr).aemeasurable)
    have hν : ν.map hf.measurable.aemeasurable = qDisk A (adjustedFamily A hb) q b K := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,adjusted_disk,← hid,Measure.map_map htr.measurable
        (giveLength_cont K).measurable]
      rfl
    rw [← hν]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν ht hf


/-- Convert the raw-length convention before taking the bounded scalar
conditional expectation. Translation and the arctangent need not commute. -/
def shiftScalar (b : ℝ) (C : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :=
  C x - (1 / boundaryCharge b) * (2 / b * Real.log (lengthFactor b))

theorem shiftScalar_meas (b : ℝ) (hc : Measurable C) : Measurable (shiftScalar b C) :=
  hc.sub measurable_const

/-- Corollary 4.10 with the conditional arctangent taken in the target
semicircle convention, at any two boundary exponents. -/
theorem family_forecast_exact (hc : Measurable C) (hr : Measurable R)
    (hid : ((sampleLaw q (familyModes A hb).toMeasure).map
      (fun z => (centeredSample A z + C z.2.1 • oneImage, R z.2.1))).map (giveLength K) =
        (diskPairLaw A hb q K).toMeasure) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map
        (giveLength K ∘ familyPredict A hb (shiftScalar b C) hr i ∘ diskRead A)) ∧
      Tendsto laws atTop (𝓝 (qDisk A (adjustedFamily A hb) q b K)) := by
  have hm := shiftScalar_meas b hc
  obtain ⟨μ,he,ht⟩ := predict_limit A ha hb hp hq hr hm
  have hf := giveLength_cont K
  refine ⟨fun i => (μ i).map hf.measurable.aemeasurable,fun i => ?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,he i,← predict_map A ha hb hp hq L hr hm i,
      Measure.map_map hf.measurable ((familyPredict_meas A hb hr hm i).comp (diskRead_meas A))]
  · let ν := ProjectionLimit.asProbability
      ((sampleLaw q (familyModes A hb).toMeasure).map (completeSample A (shiftScalar b C) R))
      (Measure.isProbabilityMeasure_map (complete_meas A hm hr).aemeasurable)
    have hν : ν.map hf.measurable.aemeasurable = qDisk A (adjustedFamily A hb) q b K := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,adjusted_disk,← hid]
      change ((sampleLaw q (familyModes A hb).toMeasure).map
        (completeSample A (shiftScalar b C) R)).map (giveLength K) =
        (((sampleLaw q (familyModes A hb).toMeasure).map (completeSample A C R)).map
          (giveLength K)).map (translateField b)
      rw [Measure.map_map hf.measurable (complete_meas A hm hr),
        Measure.map_map hf.measurable (complete_meas A hc hr),
        Measure.map_map (translate_meas b) (hf.measurable.comp (complete_meas A hc hr))]
      congr 1
      funext z
      refine Prod.ext ?_ rfl
      simp only [Function.comp_apply,giveLength,completeSample,translateField,shiftScalar,
        smul_smul,sub_smul,add_sub_assoc]
    rw [← hν]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν ht hf

end DiskDet.Semicircle
