import DiskDet.HarmonicComparison

/-! # Identify the full representative before separating the bulk

Two unit laws with the same unmarked integral have the same selected
chart. Apply this directly to the full field in a candidate embedding.
The independent Gaussian in the conclusion belongs to the selected
representative. The original law is arbitrary.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

private theorem mark_unmarked (t : Triple) {a C d : ℝ} (ha : 0 < a)
    {ρ : ProbabilityMeasure Chart} (hd : ∀ᵐ z ∂ρ.toMeasure, NoAtoms z.2.toMeasure)
    {μ : Measure Pair} (he : Unmarked t (fieldView (weyl t)) (disksAt a ρ) μ C d)
    {F : State → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, markTest t F x ∂μ) =
      ∫⁻ z, F z ∂(records t C d (representative t (weyl_meas t) a ρ)).map
        (chartRecord t a) := by
  have hA := fieldView_meas (weyl_meas t)
  have hm := mass_from_selected t (weyl_meas t)
    (selected_all t (weyl_meas t) (weyl_constants t) ha ρ)
  let K := family (measurable_slice t hA (disksAt_meas a ρ))
  have hk : Measurable (fun u => ∫⁻ z, F z ∂K u) := hF.lintegral_kernel
  rw [he _ (markTest_meas t hF),← selected_product t a C d ρ ha,
    Measure.lintegral_bind K.aemeasurable hF.aemeasurable,lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr_ae
  have hp : ∀ᵐ L ∂perimeterLaw C d, 0 < L :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hp] with L hL
  exact fixed_integral t hA hm (diffuse_from_draws (unit_separated a hd)) hL hF

theorem unmarked_unique (t : Triple) {a C D d : ℝ} (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    {ρ ν : ProbabilityMeasure Chart} {μ : Measure Pair}
    (hr : Unmarked t (fieldView (weyl t)) (disksAt a ρ) μ C d)
    (hn : Unmarked t (fieldView (weyl t)) (disksAt a ν) μ D d)
    (hv : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure) :
    C = D ∧ representative t (weyl_meas t) a ρ = representative t (weyl_meas t) a ν := by
  have hu := AtomTest.diffuse_of_unmarked t a d hc ρ ν hr hn hv
  apply chart_unique t (d := d) ha hc hd
  apply Measure.ext_of_lintegral
  intro F hF
  exact (mark_unmarked t ha hu hr hF).symm.trans (mark_unmarked t ha hv hn hF)

open Palm.MarkLimit.Block ExtraField

theorem combined_at_length (A : SmoothBasis) (a L : ℝ) (ν : ProbabilityMeasure Chart) :
    (atLength a L (combined A localCode ν)).toMeasure =
      fullAt A (boundaryCharge a) a L ν := by
  rw [← noise_unit]
  have he := Measure.map_prod_map ν.toMeasure (gaussianLaw A.e).toMeasure
    (put_meas a L) measurable_id
  rw [Measure.map_id] at he
  rw [atLength_eval,noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map (put_meas a L) (add_meas _),fullAt,atLength_eval,he,
    Measure.map_map (addBulk_meas _) ((put_meas a L).prodMap measurable_id)]
  congr 1
  funext z
  refine Prod.ext ?_ rfl
  simp only [Function.comp_apply,Prod.map,putLength,coefficients,addBulk,ExtraField.add,
    id_eq,smul_add,one_smul]
  abel

theorem combined_diffuse (A : SmoothBasis) {ν : ProbabilityMeasure Chart}
    (hv : ∀ᵐ z ∂ν.toMeasure, NoAtoms z.2.toMeasure) :
    ∀ᵐ z ∂(combined A localCode ν).toMeasure, NoAtoms z.2.toMeasure := by
  rw [← noise_unit,noise,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  apply (ae_map_iff (add_meas 1).aemeasurable Palm.diffuse_meas).mpr
  exact Measure.quasiMeasurePreserving_fst.ae hv

def fullMeasure (A : SmoothBasis) (a : ℝ) (J : H0 → Perimeter) :=
  (diskLaw A (boundaryCharge a) (boundaryCharge a)).map (fullPair A J)

theorem full_unmarked (A : SmoothBasis) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 2) :
    Unmarked target (fieldView (weyl target)) (disksAt a (combined A localCode (unitFamily A ha)))
      (fullMeasure A a (lengthFamily A ha)) (constantFamily A ha) (2 + 4/a^2) := by
  intro F hf
  have hm : Measurable (fullPair A (lengthFamily A ha)) :=
    measurable_localCode.prodMk ((lengthFamily_meas A ha).comp (measurable_extractHarmonic A.e))
  have he := forget_marks (family_law A ha).1 A A _ (charge_positive ha.1) F hf
  rw [fullMeasure,lintegral_map hf hm,he,perimeter_exponent ha.1
    (show boundaryCharge a = 2 / a + a / 2 from rfl)]
  apply lintegral_congr
  intro L
  rw [disksAt,combined_at_length]
  have hv : Measurable (fun z : Pair × Triple =>
      F (viewPair target (fieldView (weyl target)) z.1 z.2)) :=
    hf.comp (view_meas target (fieldView_meas (weyl_meas target)))
  exact (lintegral_lintegral_swap hv.aemeasurable).symm

theorem identify_from_full (A : SmoothBasis) {a C : ℝ} (ha : a ∈ Ioc (0:ℝ) 2)
    (hc : 0 < C) {ρ : ProbabilityMeasure Chart}
    (he : Unmarked target (fieldView (weyl target)) (disksAt a ρ)
      (fullMeasure A a (lengthFamily A ha)) C (2 + 4/a^2)) :
    C = constantFamily A ha ∧
      representative target (weyl_meas target) a ρ = combined A localCode (unitFamily A ha) := by
  have hu := unmarked_unique target ha.1 hc (family_positive A ha) he (full_unmarked A ha)
    (combined_diffuse A (family_diffuse A ha))
  rw [← noise_unit,representative_noise target A ha.1,family_resampling A ha,noise_unit] at hu
  exact hu

end DiskDet.TripleAction
