import DiskDet.StripBiasLimit
import DiskDet.RechartLimit

/-! # Weak convergence in the original embedding

The input is a limit of the unweighted, unshifted fields together with
their finite boundary measures in the same coordinates. The output
includes the power bias, random additive shift and unit boundary measure.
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

def record (x : Pair) : Sample := ((finite x.2).mass,x.1,(finite x.2).normalize)

theorem record_meas : Measurable record := by
  have hv : Continuous (fun x : Pair => finite x.2) := continuous_snd
  exact ((FiniteMeasure.continuous_mass.comp hv).measurable.coe_nnreal_real).prodMk
    (measurable_fst.prodMk (measurable_normalize hv))

theorem record_cont {x : Pair} (hx : finite x.2 ≠ 0) : ContinuousAt record x := by
  have hv : Continuous (fun x : Pair => finite x.2) := continuous_snd
  exact (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hv)).continuousAt.prodMk_nhds
    (continuous_fst.continuousAt.prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto (hv.tendsto x) hx))

def records (ν : ProbabilityMeasure Pair) := ν.map record_meas.aemeasurable

theorem records_positive {ν : ProbabilityMeasure Pair}
    (hn : ∀ᵐ x ∂ν.toMeasure, finite x.2 ≠ 0) :
    ∀ᵐ z ∂(records ν).toMeasure, 0 < z.1 := by
  rw [records,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff record_meas.aemeasurable
    (measurableSet_lt measurable_const measurable_fst)).mpr
  filter_upwards [hn] with x hx
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((finite x.2).mass_nonzero_iff.mpr hx))

theorem records_limit {μ : ℕ → ProbabilityMeasure Pair} {ν : ProbabilityMeasure Pair}
    (hl : Tendsto μ atTop (𝓝 ν)) (hn : ∀ᵐ x ∂ν.toMeasure, finite x.2 ≠ 0) :
    Tendsto (fun n => records (μ n)) atTop (𝓝 (records ν)) :=
  map_ae_continuous hl record_meas (hn.mono fun _ hx => record_cont hx)

def adjust (z : ℝ × Sample) := unit z.1 z.2

theorem adjust_meas : Measurable adjust := by
  unfold adjust unit
  fun_prop

theorem adjust_cont {x : Sample} (hx : 0 < x.1) :
    ContinuousAt adjust ((2:ℝ),x) := by
  unfold adjust unit
  have hn : ((2:ℝ),x).1 ≠ 0 := two_ne_zero
  have hm : ((2:ℝ),x).2.1 ≠ 0 := hx.ne'
  fun_prop (disch := assumption)

theorem disk_as_product {a : ℝ} {P : ProbabilityMeasure Sample} (h : Valid a P) :
    disk h = ((diracProba a).prod (tilted h)).map adjust_meas.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [disk,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod,
    Measure.map_map adjust_meas measurable_prodMk_left]
  rfl

theorem disk_limit {p M : ℝ} {b : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Sample}
    {P : ProbabilityMeasure Sample} (ha : ∀ n, b n ∈ Ioc (0:ℝ) 2) (ht : Tendsto b atTop (𝓝 2))
    (h : ∀ n, Valid (b n) (μ n)) (hl : Tendsto μ atTop (𝓝 P))
    (hP : ∀ᵐ x ∂P.toMeasure, 0 < x.1) (hp : 0 < p)
    (hM : ∀ᶠ n in atTop, Integrable (fun x : Sample => x.1 ^ p) (μ n).toMeasure ∧
      (∫ x, x.1 ^ p ∂(μ n).toMeasure) ≤ M) :
    Tendsto (fun n => disk (h n)) atTop (𝓝 (disk (valid_two hP))) := by
  have hu := tilted_limit ha ht h hl hP hp hM
  have hv : Tendsto (fun n => (diracProba (b n)).prod (tilted (h n))) atTop
      (𝓝 ((diracProba (2:ℝ)).prod P)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp ht).prodMk_nhds hu)
  simp_rw [disk_as_product,critical_unbiased]
  apply map_ae_continuous hv adjust_meas
  rw [ProbabilityMeasure.toMeasure_prod,diracProba,ProbabilityMeasure.coe_mk,Measure.dirac_prod]
  have hn := (ae_map_iff (show Measurable (Prod.mk (2:ℝ) : Sample → _) from
    measurable_prodMk_left).aemeasurable
    (show MeasurableSet {z : ℝ × Sample | z.1 = 2 ∧ 0 < z.2.1} from
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd.fst))).mpr
    (hP.mono fun _ hx => ⟨rfl,hx⟩)
  filter_upwards [hn] with z hz
  rcases z with ⟨c,x⟩
  change c = 2 ∧ 0 < x.1 at hz
  rw [hz.1]
  exact adjust_cont hz.2

theorem original_limit {p M : ℝ} {b : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure Pair}
    {ν : ProbabilityMeasure Pair} (ha : ∀ n, b n ∈ Ioc (0:ℝ) 2) (ht : Tendsto b atTop (𝓝 2))
    (h : ∀ n, Valid (b n) (records (μ n))) (hl : Tendsto μ atTop (𝓝 ν))
    (hn : ∀ᵐ x ∂ν.toMeasure, finite x.2 ≠ 0) (hp : 0 < p)
    (hM : ∀ᶠ n in atTop, Integrable (fun x : Pair => ((finite x.2).mass : ℝ) ^ p)
      (μ n).toMeasure ∧ (∫ x, ((finite x.2).mass : ℝ) ^ p ∂(μ n).toMeasure) ≤ M) :
    Tendsto (fun n => disk (h n)) atTop (𝓝 (disk (valid_two (records_positive hn)))) := by
  apply disk_limit ha ht h (records_limit hl hn) (records_positive hn) hp (M := M)
  filter_upwards [hM] with n hm
  have hf : Measurable (fun z : Sample => z.1 ^ p) := measurable_fst.pow_const _
  rw [records,ProbabilityMeasure.toMeasure_map,integrable_map_measure hf.aestronglyMeasurable
    record_meas.aemeasurable,integral_map record_meas.aemeasurable hf.aestronglyMeasurable]
  exact hm

end DiskDet.TripleAction.Strip
