import DiskDet.StripGaussian
import DiskDet.StripComparison
import DiskDet.ChartScale

/-! # A field test for the centered comparison

On the Gaussian side recover the harmonic part of the global field by
projection, then apply the same boundary length functional. On the
strip side it suffices to check this recovery for the centered pairs.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def globalize : LocalDual → H0 := Function.extend localCode id (fun _ => 0)

theorem globalize_meas : Measurable globalize :=
  (measurable_localCode.measurableEmbedding localCode_injective).measurable_extend
    measurable_id measurable_const

theorem globalize_code (x : H0) : globalize (localCode x) = x :=
  localCode_injective.extend_apply _ _ _

def decode (A : SmoothBasis) (J : H0 → Perimeter) (w : LocalDual) :=
  J (extractHarmonic A.e (globalize w))

theorem decode_meas (A : SmoothBasis) {J : H0 → Perimeter} (hJ : Measurable J) :
    Measurable (decode A J) :=
  hJ.comp ((measurable_extractHarmonic A.e).comp globalize_meas)

private theorem fixed (A : SmoothBasis) (q : ℝ) {u : H0} (hu : WeakHarmonic u)
    (J : H0 → Perimeter) :
    ∀ᵐ y ∂(gaussianLaw A.e).toMeasure,
      decode A J (localCode u + (1/q) • localCode y) = J u := by
  have hrec := (projection_recovery A.e A.ortho (1/q)
    (MeasurePreserving.id (gaussianLaw A.e).toMeasure)
    (H := fun _ => u) (ae_of_all _ fun _ => hu)).2.2.2.2
  filter_upwards [hrec] with y hy
  rw [decode,← map_smul,← map_add,globalize_code,add_comm]
  exact congrArg J hy

theorem free_graph (A : SmoothBasis) (a : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    ∀ᵐ z ∂(free A a hJ).toMeasure, decode A J z.1 = z.2 := by
  let q := boundaryCharge a
  let G := (gaussianLaw A.e).toMeasure
  have he : (free A a hJ).toMeasure = ((source 1).prod G).map
      (addBulk q ∘ Prod.map (initial a J) id) := by
    have hm := Measure.map_prod_map (source 1) G (initial_meas a hJ) measurable_id
    rw [Measure.map_id] at hm
    change (((source 1).map (initial a J)).prod G).map (addBulk q) = _
    rw [hm,Measure.map_map (addBulk_meas q) ((initial_meas a hJ).prodMap measurable_id)]
  have hm := (addBulk_meas q).comp ((initial_meas a hJ).prodMap measurable_id)
  letI : T2Space Perimeter := inferInstanceAs (T2Space (FiniteMeasure BoundaryPoint))
  have hs : MeasurableSet {z : Pair | decode A J z.1 = z.2} :=
    isClosed_diagonal.measurableSet.preimage
      (((decode_meas A hJ).comp measurable_fst).prodMk measurable_snd)
  rw [he]
  apply (ae_map_iff hm.aemeasurable hs).mpr
  apply (Measure.ae_prod_iff_ae_ae (hm hs)).mpr
  filter_upwards [weakHarmonic_series one_pos] with y hy
  have hh : WeakHarmonic (common q 0 y) :=
    (hy.smul _).add (weakHarmonic_one.smul _)
  exact fixed A q hh J

/-- The field marginal of the reference probability does not involve J. -/
def gaussianField (A : SmoothBasis) (a : ℝ) :=
  ((source 1).prod (gaussianLaw A.e).toMeasure).map (fun z =>
    localCode (common (boundaryCharge a) 0 z.1) + (1/boundaryCharge a) • localCode z.2)

theorem free_field (A : SmoothBasis) (a : ℝ) {J : H0 → Perimeter} (hJ : Measurable J) :
    (free A a hJ).toMeasure.map Prod.fst = gaussianField A a := by
  let G := (gaussianLaw A.e).toMeasure
  have hm := Measure.map_prod_map (source 1) G (initial_meas a hJ) measurable_id
  rw [Measure.map_id] at hm
  change ((((source 1).map (initial a J)).prod G).map (addBulk (boundaryCharge a))).map Prod.fst = _
  rw [hm,Measure.map_map (addBulk_meas _) ((initial_meas a hJ).prodMap measurable_id),
    Measure.map_map measurable_fst ((addBulk_meas _).comp
      ((initial_meas a hJ).prodMap measurable_id))]
  rfl

theorem gaussian_centered (A : SmoothBasis) {a : ℝ} (ha : 0 < a) :
    gaussianField A a = (centeredLaw A (boundaryCharge a) (boundaryCharge a)).toMeasure.map
      localCode := by
  let q := boundaryCharge a
  have hq := charge_positive ha
  have hb : Measurable (fun u : H0 => q⁻¹ • u) := by fun_prop
  have hh : Measurable (fun x => q⁻¹ • Readout.field id harmonicImage x) :=
    measurable_const.smul (Readout.measurable_field _ _)
  have he : (block harmonicImage (source q)).toMeasure =
      (source 1).map (fun x => q⁻¹ • Readout.field id harmonicImage x) := by
    rw [Sobolev.Chart.block_scale hq _ harmonic_summable]
    exact Measure.map_map hb (Readout.measurable_field _ _)
  have hs : Measurable (fun z : H0 × H0 => z.1 + z.2) := by fun_prop
  rw [centeredLaw,TwoCharge.centered,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,Sobolev.Chart.block_scale hq _ (bulk_summable A.e A.ortho),
    he,Measure.map_prod_map _ _ hb hh,Measure.map_map hs (hb.prodMap hh),
    Measure.map_map measurable_localCode (hs.comp (hb.prodMap hh))]
  have hg : Measurable (fun z : TwoCharge.Seq × H0 =>
      localCode (common (boundaryCharge a) 0 z.1) + (1/boundaryCharge a) • localCode z.2) :=
    (measurable_localCode.comp ((common_meas _ _).comp measurable_fst)).add
      (measurable_const.smul (measurable_localCode.comp measurable_snd))
  unfold gaussianField
  rw [← Measure.prod_swap (μ := (gaussianLaw A.e).toMeasure) (ν := source 1),
    Measure.map_map hg measurable_swap]
  congr 1
  funext z
  simp only [Function.comp_apply,Prod.map,Prod.fst_swap,Prod.snd_swap,common,
    zero_smul,add_zero,map_add,map_smul,one_div,q]
  rw [add_comm]

def FieldIdentity (A : SmoothBasis) (a D : ℝ) (P : ProbabilityMeasure Sample)
    (m : Sample → Triple → ℝ) : Prop :=
  ∀ f : LocalDual → ℝ≥0∞, Measurable f →
    (∫⁻ w, f w ∂gaussianField A a) =
      ENNReal.ofReal D * centeredIntegral a P m (f ∘ Prod.fst)

def LengthAgreement (A : SmoothBasis) (a : ℝ) (P : ProbabilityMeasure Sample)
    (m : Sample → Triple → ℝ) (J : H0 → Perimeter) : Prop :=
  ∀ᵐ x ∂P.toMeasure, ∀ᵐ g ∂imageHaar target,
    decode A J (base a x g (m x g)).1 = (base a x g (m x g)).2

theorem joint_of_field {A : SmoothBasis} {a D : ℝ} {P : ProbabilityMeasure Sample}
    {m : Sample → Triple → ℝ} {J : H0 → Perimeter} (hJ : Measurable J)
    (hf : FieldIdentity A a D P m) (hl : LengthAgreement A a P m J) :
    CenteredIdentity A a D P m hJ := by
  intro F hF
  let f := fun w => F (w,decode A J w)
  have hm : Measurable f := hF.comp (measurable_id'.prodMk (decode_meas A hJ))
  have he := hf f hm
  rw [← free_field A a hJ,lintegral_map hm measurable_fst] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [free_graph A a hJ] with z hz
    simp only [f,hz]
  · apply congrArg (ENNReal.ofReal D * ·)
    apply lintegral_congr_ae
    filter_upwards [hl] with x hx
    apply lintegral_congr_ae
    filter_upwards [hx] with g hg
    simp only [Function.comp_apply,f,hg]

theorem subcritical_chart (A : SmoothBasis) {a D : ℝ} {P : ProbabilityMeasure Sample}
    {m : Sample → Triple → ℝ} (ha : 0 < a) (hb : a < 2) (h : Valid a P)
    (hf : FieldIdentity A a D P m)
    (hl : LengthAgreement A a P m (Palm.radialJ ha hb)) :
    representative target (weyl_meas target) a (disk h) =
      combined A localCode (Palm.radialChart ha hb) :=
  (identify_centered A ha hb h (joint_of_field (Palm.radialJ_meas ha hb) hf hl)).2.2

end DiskDet.TripleAction.Strip
