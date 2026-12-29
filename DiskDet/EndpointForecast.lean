import DiskDet.ForecastRecord
import DiskDet.RetainedCluster
import DiskDet.SpectralNormalization

/-! # Joint recovery from any source disk to a subcritical target

The source length need not be reconstructed. We identify its centered
tilted marginal with that of the joint record used for forecasting.
Only the target disk needs the subcritical length decoder.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change ThreePoint ModeChange ModeChange.TranslationTail
open TripleAction.Palm TripleAction.Palm.MarkLimit.Block
attribute [local instance] boundarySecondCountable boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a b p q : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
    (hb : b ∈ Ioc (0:ℝ) 2)

/-- The radial chart and the subcritical decoder use the same joint law
of Fourier coefficients and normalized boundary measure. -/
theorem subcritical_modes (hs : b < 2) :
    (familyModes A hb).toMeasure =
      (radialRecord (show b ∈ Ioo (0:ℝ) 2 from ⟨hb.1,hs⟩)).toMeasure := by
  let h : b ∈ Ioo (0:ℝ) 2 := ⟨hb.1,hs⟩
  rw [familyModes,unitFamily,dif_pos hs,modes_eq,biasedModes,← sampled h,← source_eq h]
  have he := SubcriticalRadial.sample_length (radial_charge_pos h) hb.1 hs
  rw [← source_eq h] at he
  apply Measure.map_congr
  filter_upwards [he,ThreePoint.sample_length h,(source_ac h).ae_le (inserted_eq h)] with x hx hy heq
  refine Prod.ext hx.1 ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [hy,heq]
  exact hx.2

variable (hp : 0 < p) (hq : 0 < q) (L K : ℝ≥0)

/-- After centering, the normalized spectral tilt agrees with the first
marginal of the joint record, including when the source exponent is two. -/
theorem adjusted_record (hs : b < 2) (i : ℕ × ℕ) :
    (adjustedTilt A ha hb hp hq L i).map (diskRead A) =
      (Retained.jointWeight A energyDet (MobiusChart.second TripleAction.target)
        (parameters hp ha.1) (parameters hq hb.1) (familyModes A ha).toMeasure
        (4/a^2-2) (show b ∈ Ioo (0:ℝ) 2 from ⟨hb.1,hs⟩) i).map Prod.fst := by
  let h : b ∈ Ioo (0:ℝ) 2 := ⟨hb.1,hs⟩
  rw [adjusted_tilt_eq,Measure.map_map (diskRead_meas A) (translate_meas a),
    show diskRead A ∘ translateField a = diskRead A from center_translate A a,
    spectralTilt_eq,diskTilt_map,
    Retained.jointWeight_field A (b := parameters hq hb.1) h energyDet_formula
      (family_data A ha hp) rfl]
  unfold familyTilt familyWeight
  rw [subcritical_modes A hb hs]
  rfl

/-- Corollary 4.12 with any source exponent in (0,2] and any target in
(0,2). The output perimeter K may differ from the input perimeter L. -/
theorem adjusted_recovery (hs : b < 2) :
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map
        (translateField b ∘ (Forecast.giveLength K ∘ Forecast.adjust A K (b := parameters hq hb.1)
          (show b ∈ Ioo (0:ℝ) 2 from ⟨hb.1,hs⟩) i) ∘ diskRead A)) ∧
      Tendsto laws atTop (𝓝 (qDisk A (adjustedFamily A hb) q b K)) := by
  let h : b ∈ Ioo (0:ℝ) 2 := ⟨hb.1,hs⟩
  have hc : Continuous (translateField b) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  obtain ⟨μ,he,ht⟩ := Retained.cross_record A (b := parameters hq hb.1) h
    energyDet_formula (family_data A ha hp) rfl K
  refine ⟨fun i => (μ i).map hc.measurable.aemeasurable,fun i => ?_,?_⟩
  · have hf := (Forecast.giveLength_cont K).measurable.comp (Forecast.adjust_meas A K (b := parameters hq hb.1) h i)
    rw [ProbabilityMeasure.toMeasure_map,he i,
      ← Function.comp_assoc (translateField b) (Forecast.giveLength K ∘ Forecast.adjust A K (b := parameters hq hb.1) h i) (diskRead A),
      ← Measure.map_map (hc.measurable.comp hf) (diskRead_meas A),
      adjusted_record A ha hb hp hq L hs,Measure.map_map (hc.measurable.comp hf) measurable_fst,
      ← Function.comp_assoc (Forecast.giveLength K) (Forecast.adjust A K (b := parameters hq hb.1) h i) Prod.fst,
      Measure.map_map hc.measurable (hf.comp measurable_fst)]
    rfl
  · have heq : qDisk A (adjustedFamily A hb) q b K =
        (qDisk A (ensemble h) q b K).map hc.measurable.aemeasurable := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,adjusted_subcritical A hb hs,disk_translation h,same_ensemble]
    rw [heq]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hc


open Retained Forecast

include hp in
/-- Keep both the centered field and the source length, without any
assumption that the length is a function of the field. -/
theorem joint_family :
    (qDisk A (adjustedFamily A ha) p a L).toMeasure.map (observePair A) =
      ((sampleLaw p (familyModes A ha).toMeasure).map (retain A)).map (giveLength L) := by
  have hi : observePair A ∘ translateField a = observePair A :=
    funext fun z => Prod.ext (congrFun (center_translate A a) z) rfl
  rw [adjusted_disk,Measure.map_map (observePair_meas A) (translate_meas a),hi,diskPairLaw,
    Measure.map_map (giveLength_cont L).measurable (retain_meas A)]
  let μ := (unitFamily A ha).toMeasure
  let ν := SequenceLaw.source p
  let f := background a L ∘ recoverChart
  let g := recordAt a
  have hf := (background_continuous a L).measurable.comp recoverChart_meas
  have hg := recordAt_meas a
  have he : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf measurable_id
  have hd : ν.prod (μ.map g) = (ν.prod μ).map (Prod.map id g) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν μ measurable_id hg
  have ho := FixedBoundary.measurable_observe («B» := Perimeter) (bulk A.e)
  have hr := observePair_meas A
  have hk := (giveLength_cont L).measurable.comp (retain_meas A)
  rw [qDisk,jointLaw_eq A _ hp,scaled,ProbabilityMeasure.toMeasure_map,
    globalFamily,ProbabilityMeasure.toMeasure_map,sampleLaw,← record_law]
  rw [Measure.map_map (background_continuous a L).measurable recoverChart_meas,
    he,hd,Measure.map_map hr ho,Measure.map_map (hr.comp ho) (hf.prodMap measurable_id),
    Measure.map_map hk (measurable_id.prodMap hg),← Measure.prod_swap (μ := μ) (ν := ν),
    Measure.map_map (hk.comp (measurable_id.prodMap hg)) measurable_swap]
  apply Measure.map_congr
  filter_upwards [family_erase A ha hp] with z hz
  exact Prod.ext (hz L) rfl

theorem adjusted_joint (hs : b < 2) (i : ℕ × ℕ) :
    (adjustedTilt A ha hb hp hq L i).map (observePair A) =
      (jointWeight A energyDet (MobiusChart.second TripleAction.target)
        (parameters hp ha.1) (parameters hq hb.1) (familyModes A ha).toMeasure
        (4/a^2-2) (show b ∈ Ioo (0:ℝ) 2 from ⟨hb.1,hs⟩) i).map (giveLength L) := by
  have hm := (familyWeight_meas A ha hb hp hq i).comp
    (show Measurable (Prod.fst : DiskPair → H0) from measurable_fst)
  let μ := (qDisk A (adjustedFamily A ha) p a L).toMeasure
  let ν := (sampleLaw p (familyModes A ha).toMeasure).map (retain A)
  have h₁ := map_normalized μ (observePair_meas A) hm
  have h₂ := map_normalized ν (giveLength_cont L).measurable hm
  have he : μ.map (observePair A) = ν.map (giveLength L) := joint_family A ha hp L
  rw [he] at h₁
  have h := h₁.trans h₂.symm
  unfold adjustedTilt
  rw [spectralWeight_eq]
  unfold familyWeight at h
  rw [subcritical_modes A hb hs] at h
  unfold TripleAction.Palm.MarkLimit.Block.diskWeight familyWeight
  rw [subcritical_modes A hb hs]
  exact h

/-- Proposition 4.13 for every source and every different subcritical
target. The original boundary record forces singularity of all limits. -/
theorem adjusted_unmodified (hs : b < 2) (hL : 0 < L) (hne : a ≠ b) :
    let Q := qDisk A (adjustedFamily A hb) q b L
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map (observePair A)) ∧
      ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
        IsTightMeasureSet (range fun k => (laws (i k)).toMeasure) ∧
        (∃ μ : Ensemble, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => laws (i (s k))) atTop (𝓝 μ)) ∧
        (∀ μ : Ensemble, Tendsto (laws ∘ i) atTop (𝓝 μ) →
          μ.toMeasure.map Prod.fst = Q.toMeasure.map (centerField A) ∧
          μ.toMeasure.MutuallySingular (Q.toMeasure.map (observePair A))) := by
  let c := parameters hq hb.1
  let h : c.β ∈ Ioo (0:ℝ) 2 := ⟨hb.1,hs⟩
  have hr : rate (parameters hp ha.1) ≠ rate c := by
    change speed (boundaryCharge a) a ≠ speed (boundaryCharge b) b
    rw [speed_eq ha.1,speed_eq hb.1]
    exact UnmodifiedBoundary.different_speeds ha.1 hb.1 hne
  obtain ⟨f,hf,ht,hl⟩ := from_record A (b := c) h energyDet_formula
    (family_data A ha hp) rfl hr
  have h₁ : (qDisk A (adjustedFamily A hb) q b L).toMeasure.map (centerField A) =
      (radialTarget A c h).toMeasure := by
    rw [adjusted_subcritical A hb hs,centered_ensemble,← same_ensemble h]
    exact centered_eq_target A L h
  have h₂ : (qDisk A (adjustedFamily A hb) q b L).toMeasure.map (observePair A) =
      ((radialTarget A c h).toMeasure.map (keep A h)).map (giveLength L) := by
    rw [joint_family A hb hq L,subcritical_modes A hb hs,target_eq]
    rfl
  refine ⟨fun i => resize L (f i),fun i => ?_,fun i hi => ?_⟩
  · change (resize L (f i)).toMeasure = _
    rw [adjusted_joint A ha hb hp hq L hs,resize,ProbabilityMeasure.toMeasure_map,hf]
  obtain ⟨hT,⟨μ,s,hsm,hlim⟩,hAll⟩ := hl i hi
  refine ⟨resize_tight L hT,⟨resize L μ,s,hsm,resize_limit L hlim⟩,?_⟩
  intro ν hν
  obtain ⟨ρ,u,hu,hρ,rfl⟩ := resize_lift L (ht.comp hi) hν
  obtain ⟨hF,hS⟩ := (hl (fun k => i (u k)) (hi.comp hu.tendsto_atTop)).2.2 ρ hρ
  constructor
  · rw [resize_field,hF,h₁]
  · rw [h₂]
    exact (length_embedding hL).mutuallySingular_map hS


/-- Push the tilted pair to the probability record without using either decoder. -/
theorem adjusted_joint_sample (i : ℕ × ℕ) :
    let d := family_data A ha hp
    let e := family_data A hb hq
    (adjustedTilt A ha hb hp hq L i).map (observePair A) =
      ((ModeChange.tilted (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target) i).map
        (retain A)).map (giveLength L) := by
  intro d e
  let D := familyWeight A ha hb hp hq i
  let ν := sampleLaw p (familyModes A ha).toMeasure
  let μ := (qDisk A (adjustedFamily A ha) p a L).toMeasure
  let F := giveLength L ∘ retain A
  let R := ratioAt (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target) i
  have hm := (familyWeight_meas A ha hb hp hq i).comp
    (show Measurable (Prod.fst : DiskPair → H0) from measurable_fst)
  have hF := (giveLength_cont L).measurable.comp (retain_meas A)
  have h₁ := map_normalized μ (observePair_meas A) hm
  have h₂ := map_normalized ν hF hm
  have he : μ.map (observePair A) = ν.map F := by
    rw [show μ.map (observePair A) = _ from joint_family A ha hp L,
      Measure.map_map (giveLength_cont L).measurable (retain_meas A)]
  rw [he] at h₁
  have h := h₁.trans h₂.symm
  have hr : D ∘ centeredSample A =ᵐ[ν] R ∘ head i.1 i.2 := by
    unfold D familyWeight
    rw [density_eq A energyDet_formula d e]
    filter_upwards [extract_sample A d i.1 i.2] with z hz
    exact congrArg R hz
  unfold adjustedTilt
  rw [spectralWeight_eq,Measure.map_map (giveLength_cont L).measurable (retain_meas A)]
  refine h.trans (congrArg (Measure.map F) ?_)
  apply withDensity_congr_ae
  have hi : (∫⁻ z, D (centeredSample A z) ∂ν) = ∫⁻ z, R (head i.1 i.2 z) ∂ν :=
    lintegral_congr_ae hr
  filter_upwards [hr] with z hz
  change D (centeredSample A z) / (∫⁻ z, D (centeredSample A z) ∂ν) =
    R (head i.1 i.2 z) / ∫⁻ z, R (head i.1 i.2 z) ∂ν
  rw [hi]
  exact congrArg (fun x : ℝ≥0∞ => x / ∫⁻ z, R (head i.1 i.2 z) ∂ν) hz

theorem family_record_full :
    ∀ᵐ z ∂(familyModes A hb).toMeasure, z.2.toMeasure.IsOpenPosMeasure := by
  rw [← record_law]
  apply (ae_map_iff (recordAt_meas b).aemeasurable (full_meas
    (ν := fun w : Record => w.2.toMeasure) (measurable_subtype_coe.comp measurable_snd))).mpr
  filter_upwards [family_geometry A hb] with z hz
  letI := hz.1
  constructor
  rintro U hU ⟨x,hx⟩
  let f := PerimeterDraw.rim
  have hV := hU.preimage f.symm.continuous
  have hv := (hV.measure_pos (chartCircle z).toMeasure
    ⟨f x,show f.symm (f x) ∈ U from hx⟩).ne'
  rw [chartCircle,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    PerimeterDraw.rim.continuous.measurable hV.measurableSet] at hv
  exact hv

/-- Tightness and the target field marginal include the critical target.
For singularity it suffices to identify the target length from its centered
field. This condition is used only in the last implication. -/
theorem adjusted_limits (hL : 0 < L) (hne : a ≠ b) :
    let Q := qDisk A (adjustedFamily A hb) q b L
    ∃ laws : ℕ × ℕ → Ensemble,
      (∀ i, (laws i).toMeasure = (adjustedTilt A ha hb hp hq L i).map (observePair A)) ∧
      ∀ i : ℕ → ℕ × ℕ, Tendsto i atTop atTop →
        IsTightMeasureSet (range fun k => (laws (i k)).toMeasure) ∧
        (∃ μ : Ensemble, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun k => laws (i (s k))) atTop (𝓝 μ)) ∧
        (∀ μ : Ensemble, Tendsto (laws ∘ i) atTop (𝓝 μ) →
          μ.toMeasure.map Prod.fst = Q.toMeasure.map (centerField A) ∧
          ∀ R : H0 → ProbabilityMeasure Boundary, Measurable R →
            (∀ᵐ z ∂sampleLaw q (familyModes A hb).toMeasure, R (centeredSample A z) = z.2.2) →
            μ.toMeasure.MutuallySingular (Q.toMeasure.map (observePair A))) := by
  let d := family_data A ha hp
  let e := family_data A hb hq
  let U := ModeChange.tilted (diskData A d) (diskData A e) (MobiusChart.second TripleAction.target)
  have hr : rate (parameters hp ha.1) ≠ rate (parameters hq hb.1) := by
    change speed (boundaryCharge a) a ≠ speed (boundaryCharge b) b
    rw [speed_eq ha.1,speed_eq hb.1]
    exact UnmodifiedBoundary.different_speeds ha.1 hb.1 hne
  letI hu (i) : IsProbabilityMeasure (U i) := (match_blocks A d e i).1
  let f (i) := ProjectionLimit.asProbability ((U i).map (retain A))
    (Measure.isProbabilityMeasure_map (retain_meas A).aemeasurable)
  obtain ⟨_,g,hg,ht⟩ := change_disk A energyDet_formula d e
  have he : fieldLaw ∘ f = g := by
    funext i
    apply ProbabilityMeasure.toMeasure_injective
    change ((U i).map (retain A)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (retain_meas A),hg,reweighted_eq A energyDet_formula d e]
    rfl
  have hT : Tendsto (fieldLaw ∘ f) atTop (𝓝 (familyCenter A hb hq)) := he.symm ▸ ht
  refine ⟨fun i => resize L (f i),fun i => (adjusted_joint_sample A ha hb hp hq L i).symm,
    fun i hi => ?_⟩
  have hseq : Tendsto (fieldLaw ∘ (f ∘ i)) atTop (𝓝 (familyCenter A hb hq)) := hT.comp hi
  obtain ⟨μ,s,hsm,hlim⟩ := exists_limit hseq
  refine ⟨resize_tight L (tight hseq),⟨resize L μ,s,hsm,resize_limit L hlim⟩,?_⟩
  intro ν hν
  obtain ⟨ρ,u,hu',hρ,rfl⟩ := resize_lift L hseq hν
  have hF := first_limit (p := fun k => f (i (u k))) (hseq.comp hu'.tendsto_atTop) hρ
  constructor
  · rw [resize_field,hF,adjusted_disk,Measure.map_map (measurable_centerField A)
      (translate_meas b),center_translate]
    exact (family_identification A hb hq L).symm
  intro R hm hR
  have hfull : ∀ᵐ w ∂(familyCenter A hb hq).toMeasure, (R w).toMeasure.IsOpenPosMeasure := by
    apply (ae_map_iff (measurable_centeredSample A).aemeasurable
      (full_meas (ν := fun w => (R w).toMeasure) (measurable_subtype_coe.comp hm))).mpr
    have hs : ∀ᵐ z ∂sampleLaw q (familyModes A hb).toMeasure, (z.2.2 : Measure Boundary).IsOpenPosMeasure := by
      unfold sampleLaw
      exact Measure.quasiMeasurePreserving_snd.ae (family_record_full A hb)
    filter_upwards [hs,hR] with z hz hrz
    rw [hrz]
    exact hz
  have hmap : (familyCenter A hb hq).toMeasure.map (fun x => (x,R x)) =
      (sampleLaw q (familyModes A hb).toMeasure).map (retain A) := by
    change ((sampleLaw q (familyModes A hb).toMeasure).map (centeredSample A)).map _ = _
    rw [Measure.map_map (show Measurable (fun x => (x,R x)) from measurable_id.prodMk hm) (measurable_centeredSample A)]
    exact Measure.map_congr (hR.mono fun z hz => Prod.ext rfl hz)
  have hμ := joint_dom d e A (hi.comp hu'.tendsto_atTop)
    (p := fun k => f (i (u k))) (fun _ => rfl) hρ
  have hQ (τ : ℝ) : ((familyCenter A hb hq).toMeasure.map (fun x => (x,R x))).map
      (Retained.turn (rate (parameters hq hb.1)) τ) ≪ (familyCenter A hb hq).toMeasure.map (fun x => (x,R x)) := by
    rw [hmap]
    exact target_ac e A τ
  have hS := graph_singular R hm hr (congrArg ProbabilityMeasure.toMeasure hF) hfull hμ hQ
  rw [joint_family A hb hq L,← hmap]
  exact (length_embedding hL).mutuallySingular_map hS

end DiskDet.Semicircle
