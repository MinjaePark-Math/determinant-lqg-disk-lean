import DiskDet.EndpointForecast
import DiskDet.FamilyModeReadout

/-! # Restoring a fixed-perimeter law from the joint Fourier record

A scalar function of the harmonic modes restores the constant, and a
probability-valued function restores the unit length. The independent
Dirichlet coordinates enter only through the centered observed field.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace DiskDet.Semicircle
open Sobolev Sobolev.Change ThreePoint ModeChange ModeChange.TranslationTail
open TripleAction TripleAction.Palm TripleAction.Palm.MarkLimit.Block
open PerimeterDraw CriticalLocalization HarmonicMass Forecast Retained
attribute [local instance] boundarySecondCountable boundaryBorel PerimeterDraw.perimeter_countable PerimeterDraw.perimeter_pseudo
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable (A : SmoothBasis) {a p : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) (hp : 0 < p)
  {C : (ℕ → ℝ) → ℝ} {R : (ℕ → ℝ) → ProbabilityMeasure Boundary}

include hp in
theorem centered_read_length (hR : Measurable R)
    (he : ∀ᵐ z ∂(unitFamily A ha).toMeasure, R (recordAt a z).1 = (recordAt a z).2) :
    ∀ᵐ z ∂sampleLaw p (familyModes A ha).toMeasure,
      (R ∘ Subcritical.Raw.read A) (centeredSample A z) = z.2.2 := by
  have hv : ∀ᵐ w ∂(familyModes A ha).toMeasure, R w.1 = w.2 := by
    rw [← record_law]
    have hd : MeasurableSet {w : TranslationTail.Record | R w.1 = w.2} :=
      ((hR.comp measurable_fst).prodMk measurable_snd)
        (isClosed_eq continuous_fst continuous_snd).measurableSet
    exact (ae_map_iff (recordAt_meas a).aemeasurable hd).mpr he
  have hm := all_read A (family_data A ha hp)
  unfold sampleLaw at hm ⊢
  filter_upwards [hm,Measure.quasiMeasurePreserving_snd.ae hv] with z hz hr
  rw [Function.comp_apply,hz]
  exact hr

include hp in
theorem restore_family (K : ℝ≥0) (hC : Measurable C) (hR : Measurable R)
    (he : ∀ᵐ z ∂(unitFamily A ha).toMeasure,
      R (recordAt a z).1 = (recordAt a z).2 ∧
      C (recordAt a z).1 = localRead average (putLength K (coefficients a K,z)).1) :
    ((sampleLaw p (familyModes A ha).toMeasure).map
      (fun z => (centeredSample A z + C z.2.1 • oneImage, R z.2.1))).map (giveLength K) =
        (diskPairLaw A ha p K).toMeasure := by
  let μ := (unitFamily A ha).toMeasure
  let ν := SequenceLaw.source p
  let f := background a K ∘ recoverChart
  let g := recordAt a
  have hf := (background_continuous a K).measurable.comp recoverChart_meas
  have hg := recordAt_meas a
  have hu : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hf measurable_id
  have hd : ν.prod (μ.map g) = (ν.prod μ).map (Prod.map id g) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν μ measurable_id hg
  have ho := FixedBoundary.measurable_observe («B» := Perimeter) (bulk A.e)
  have hr : Measurable (fun z : Change.Sample =>
      (centeredSample A z + C z.2.1 • oneImage, R z.2.1)) :=
    ((measurable_centeredSample A).add ((hC.comp measurable_snd.fst).smul
      measurable_const)).prodMk (hR.comp measurable_snd.fst)
  have hk := (giveLength_cont K).measurable.comp hr
  rw [Measure.map_map (giveLength_cont K).measurable hr,diskPairLaw,qDisk,
    jointLaw_eq A _ hp,scaled,ProbabilityMeasure.toMeasure_map,
    globalFamily,ProbabilityMeasure.toMeasure_map,sampleLaw,← record_law]
  rw [Measure.map_map (background_continuous a K).measurable recoverChart_meas,
    hu,hd,Measure.map_map ho (hf.prodMap measurable_id),
    Measure.map_map hk (measurable_id.prodMap hg),← Measure.prod_swap (μ := μ) (ν := ν),
    Measure.map_map (hk.comp (measurable_id.prodMap hg)) measurable_swap]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_fst.ae (family_sound A ha),
    Measure.quasiMeasurePreserving_fst.ae (family_series A ha)] with z hz hx hs
  change giveLength K (centeredSample A (z.2,recordAt a z.1) + C (recordAt a z.1).1 • oneImage,
      R (recordAt a z.1).1) =
    ((background a K (recoverChart z.1)).1 + Readout.field id (bulk A.e) z.2,
      (background a K (recoverChart z.1)).2)
  rw [hz.1,hz.2,family_put_average,expand_sound ha.1 hx K]
  refine Prod.ext ?_ rfl
  simp only [giveLength,centeredSample,harmonicSum,hs.tsum_eq]
  abel

end DiskDet.Semicircle
