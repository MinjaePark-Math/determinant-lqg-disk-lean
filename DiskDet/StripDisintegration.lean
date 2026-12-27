import DiskDet.StripDiskLaw
import DiskDet.FullChartComparison

/-! # Integrating the strip zero mode before choosing the three marks

After forgetting the two marks, the reciprocal square of the perimeter
removes their sampling bias. The Jacobian and the remaining random
power of the initial length give a single normalization for all tests.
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

variable {a : ℝ} {P : ProbabilityMeasure Sample}

def scale (a : ℝ) (P : ProbabilityMeasure Sample) := 2 / a * mean a P

theorem scale_pos (ha : 0 < a) (h : Valid a P) : 0 < scale a P :=
  mul_pos (by positivity) h.mean_pos

def rawIntegral (a : ℝ) (P : ProbabilityMeasure Sample) (F : Pair → ℝ≥0∞) :=
  ∫⁻ x, ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp ((a - boundaryCharge a)*c)) *
    (ENNReal.ofReal ((stripLength x.1 a c) ^ (-(2:ℝ))) *
      F (shifted a c (stripLength x.1 a c) x)) ∂volume ∂P.toMeasure

def sliceTest (a : ℝ) (F : Pair → ℝ≥0∞) (L : ℝ) (x : Sample) :=
  F (putLength L (coefficients a L,unit a x))

theorem slice_meas {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun z : ℝ × Sample => sliceTest a F z.1 z.2) := by
  have hv : Measurable (fun z : ℝ × Sample => asPerimeter (unit a z.2).2) :=
    (show Continuous asPerimeter from ProbabilityMeasure.toFiniteMeasure_continuous).measurable.comp
      ((unit_meas a).comp measurable_snd).snd
  apply hF.comp
  apply Measurable.prodMk
  · simp only [coefficients,unit]
    fun_prop
  · exact dilation_cont.measurable.comp (measurable_fst.real_toNNReal.prodMk hv)

theorem integrate_slice (h : Valid a P) {F : Pair → ℝ≥0∞} (hF : Measurable F) (L : ℝ) :
    (∫⁻ x, sliceTest a F L x ∂(tilted h).toMeasure) =
      ∫⁻ y, F y ∂(disksAt a (disk h) L).toMeasure := by
  rw [disksAt,atLength_eval,lintegral_map hF (put_meas a L),disk,
    ProbabilityMeasure.toMeasure_map]
  exact (lintegral_map (μ := (tilted h).toMeasure)
    (hF.comp (put_meas a L)) (unit_meas a)).symm

theorem zero_mode (ha : 0 < a) (h : Valid a P) (F : Pair → ℝ≥0∞) :
    rawIntegral a P F =
      ∫⁻ x, ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (weight a x) *
        (ENNReal.ofReal (2/a * L ^ (-(2 + 4/a^2))) * sliceTest a F L x)
        ∂volume ∂P.toMeasure := by
  apply lintegral_congr_ae
  filter_upwards [h.positive] with x hx
  refine (Semicircle.strip_unmarked_integral hx ha
    (fun c L => F (shifted a c L x))).trans ?_
  apply lintegral_congr
  intro L
  simp only [shift_eq ha,exponent_eq ha,sliceTest,weight]
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hx _).le,
    show -2-4/a^2 = -(2+4/a^2) by ring]
  congr 2
  ring

private theorem fixed_length (h : Valid a P) (L : ℝ) {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (weight a x) * (ENNReal.ofReal (2/a * L ^ (-(2+4/a^2))) * f x)
      ∂P.toMeasure) =
    ENNReal.ofReal (scale a P * L ^ (-(2+4/a^2))) * ∫⁻ x, f x ∂(tilted h).toMeasure := by
  let b := ENNReal.ofReal (2/a * L ^ (-(2+4/a^2)))
  have hb : Measurable (fun x => b * f x) := measurable_const.mul hf
  refine (lintegral_withDensity_eq_lintegral_mul P.toMeasure
    (weight_meas a).ennreal_ofReal hb).symm.trans ?_
  rw [unnormalize h,lintegral_smul_measure,lintegral_const_mul _ hf,smul_eq_mul,← mul_assoc]
  unfold b scale
  rw [← ENNReal.ofReal_mul h.mean_pos.le]
  congr 2
  ring

private theorem swap_length (a : ℝ) (P : ProbabilityMeasure Sample)
    {f : ℝ → Sample → ℝ≥0∞} (hf : Measurable (fun z : ℝ × Sample => f z.1 z.2)) :
    (∫⁻ x, ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (weight a x) *
        (ENNReal.ofReal (2/a * L ^ (-(2 + 4/a^2))) * f L x) ∂volume ∂P.toMeasure) =
    ∫⁻ L in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (weight a x) *
        (ENNReal.ofReal (2/a * L ^ (-(2 + 4/a^2))) * f L x) ∂P.toMeasure ∂volume := by
  have hr : Measurable (fun L : ℝ => ENNReal.ofReal (2/a * L ^ (-(2 + 4/a^2)))) := by fun_prop
  exact lintegral_lintegral_swap (Measurable.aemeasurable
    (((weight_meas a).ennreal_ofReal.comp measurable_fst).mul
      ((hr.comp measurable_snd).mul (hf.comp measurable_swap))))

private theorem perimeter_integral (C d : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ L, g L ∂perimeterLaw C d) =
      ∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (C * L ^ (-d)) * g L := by
  have hd : Measurable (fun L : ℝ => ENNReal.ofReal (C * L ^ (-d))) := by fun_prop
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g

private theorem slice_density (h : Valid a P) {F : Pair → ℝ≥0∞} (hF : Measurable F) (L : ℝ) :
    (∫⁻ x, ENNReal.ofReal (weight a x) *
      (ENNReal.ofReal (2/a * L ^ (-(2+4/a^2))) * sliceTest a F L x) ∂P.toMeasure) =
    ENNReal.ofReal (scale a P * L ^ (-(2+4/a^2))) *
      ∫⁻ y, F y ∂(disksAt a (disk h) L).toMeasure := by
  have ht : Measurable (sliceTest a F L) :=
    hF.comp ((put_meas a L).comp (unit_meas a))
  rw [fixed_length h L ht,integrate_slice h hF]

theorem disintegrate (ha : 0 < a) (h : Valid a P) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    rawIntegral a P F =
      ∫⁻ L, ∫⁻ y, F y ∂(disksAt a (disk h) L).toMeasure
        ∂perimeterLaw (scale a P) (2 + 4/a^2) := by
  have hs := slice_meas (a := a) hF
  refine (zero_mode ha h F).trans ((swap_length a P (f := sliceTest a F) hs).trans ?_)
  rw [perimeter_integral]
  exact lintegral_congr (slice_density h hF)

def orbitTest (t : Triple) (F : Pair → ℝ≥0∞) (x : Pair) :=
  ∫⁻ g, F (viewPair t (fieldView (weyl t)) x g) ∂imageHaar t

theorem orbit_meas (t : Triple) {F : Pair → ℝ≥0∞} (hF : Measurable F) :
    Measurable (orbitTest t F) :=
  (hF.comp (view_meas t (fieldView_meas (weyl_meas t)))).lintegral_prod_right'

/-- The factor D accounts for the choices of Haar measure and of the
infinite strip measure. The identity precedes fixing the perimeter. -/
def RawEmbedding (a D : ℝ) (P : ProbabilityMeasure Sample) (μ : Measure Pair) : Prop :=
  ∀ F : Pair → ℝ≥0∞, Measurable F →
    (∫⁻ y, F y ∂μ) = ENNReal.ofReal D * rawIntegral a P (orbitTest target F)

variable {D : ℝ}

theorem unmarked (ha : 0 < a) (h : Valid a P) (hD : 0 < D)
    {μ : Measure Pair} (he : RawEmbedding a D P μ) :
    Unmarked target (fieldView (weyl target)) (disksAt a (disk h)) μ
      (D * scale a P) (2 + 4/a^2) := by
  intro F hF
  rw [he _ hF,disintegrate ha h (orbit_meas target hF)]
  have hs : perimeterLaw (D * scale a P) (2 + 4/a^2) =
      ENNReal.ofReal D • perimeterLaw (scale a P) (2 + 4/a^2) := by
    ext s hs
    rw [perimeterLaw,perimeterLaw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hs,
      withDensity_apply _ hs,← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun L => by rw [mul_assoc,ENNReal.ofReal_mul hD.le]
  rw [hs,lintegral_smul_measure]
  rfl

open Palm.MarkLimit.Block

theorem identify (A : SmoothBasis) (ha : a ∈ Ioc (0:ℝ) 2) (h : Valid a P) (hD : 0 < D)
    (he : RawEmbedding a D P
      (((constantLaw (boundaryCharge a)).prod (SequenceLaw.source (boundaryCharge a))).map
        (readPair (lengthFamily A ha)))) :
    D * scale a P = constantFamily A ha ∧
      representative target (weyl_meas target) a (disk h) = unitFamily A ha :=
  identify_from_harmonic A ha (mul_pos hD (scale_pos ha.1 h)) (unmarked ha.1 h hD he)

/-- The unseparated strip field can be used directly. Independence in
the three-point chart is a conclusion of the comparison. -/
theorem identify_full (A : SmoothBasis) (ha : a ∈ Ioc (0:ℝ) 2) (h : Valid a P)
    (hD : 0 < D) (he : RawEmbedding a D P (fullMeasure A a (lengthFamily A ha))) :
    D * scale a P = constantFamily A ha ∧
      representative target (weyl_meas target) a (disk h) =
        combined A localCode (unitFamily A ha) :=
  identify_from_full A ha (mul_pos hD (scale_pos ha.1 h)) (unmarked ha.1 h hD he)

end DiskDet.TripleAction.Strip
