import DiskDet.HarmonicComparison
import DiskDet.SemicirclePerimeterIntegral

/-! # Perimeter bias of the strip disk

The first coordinate is total boundary mass before subtracting the
constant. The chart retains the unshifted local field and the boundary
measure divided by its mass. They need not be independent.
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

abbrev Sample := ℝ × Chart

def exponent (a : ℝ) := 4 / a^2 - 1

def weight (a : ℝ) (x : Sample) : ℝ := x.1 ^ exponent a

def mean (a : ℝ) (P : ProbabilityMeasure Sample) := ∫ x, weight a x ∂P.toMeasure

structure Valid (a : ℝ) (P : ProbabilityMeasure Sample) : Prop where
  positive : ∀ᵐ x ∂P.toMeasure, 0 < x.1
  moment : Integrable (weight a) P.toMeasure

def unit (a : ℝ) (x : Sample) : Chart :=
  (x.2.1 - (2 / a * Real.log x.1) • localCode oneImage,x.2.2)

theorem unit_meas (a : ℝ) : Measurable (unit a) := by
  unfold unit
  fun_prop

theorem weight_meas (a : ℝ) : Measurable (weight a) :=
  measurable_fst.pow_const _

variable {a : ℝ} {P : ProbabilityMeasure Sample}

theorem Valid.mean_pos (h : Valid a P) : 0 < mean a P := by
  have hp : ∀ᵐ x ∂P.toMeasure, 0 < weight a x :=
    h.positive.mono fun _ hx => Real.rpow_pos_of_pos hx _
  have hs : Function.support (weight a) =ᵐ[P.toMeasure] univ :=
    hp.mono fun _ hx => propext (iff_true_intro hx.ne')
  unfold mean
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hx => hx.le) h.moment,
    measure_congr hs,measure_univ]
  exact one_pos

theorem Valid.mass (h : Valid a P) :
    (∫⁻ x, ENNReal.ofReal (weight a x) ∂P.toMeasure) = ENNReal.ofReal (mean a P) :=
  (ofReal_integral_eq_lintegral_ofReal h.moment
    (h.positive.mono fun _ hx => (Real.rpow_pos_of_pos hx _).le)).symm

def tilted (h : Valid a P) : ProbabilityMeasure Sample :=
  ⟨P.toMeasure.withDensity (DiskDet.Boundary.normalize P.toMeasure
    (fun x => ENNReal.ofReal (weight a x))),
    DiskDet.Boundary.normalize_isProbability _ (weight_meas a).ennreal_ofReal
      (by rw [h.mass]; exact (ENNReal.ofReal_pos.mpr h.mean_pos).ne')
      (by rw [h.mass]; exact ENNReal.ofReal_ne_top)⟩

def disk (h : Valid a P) : ProbabilityMeasure Chart :=
  (tilted h).map (unit_meas a).aemeasurable

theorem density (h : Valid a P) : (tilted h).toMeasure =
    (ENNReal.ofReal (mean a P))⁻¹ •
      P.toMeasure.withDensity (fun x => ENNReal.ofReal (weight a x)) := by
  ext s hs
  simp only [tilted,ProbabilityMeasure.coe_mk,Measure.smul_apply,smul_eq_mul,
    withDensity_apply _ hs,DiskDet.Boundary.normalize,h.mass,div_eq_mul_inv]
  rw [lintegral_mul_const _ (weight_meas a).ennreal_ofReal,mul_comm]

theorem unnormalize (h : Valid a P) :
    P.toMeasure.withDensity (fun x => ENNReal.ofReal (weight a x)) =
      ENNReal.ofReal (mean a P) • (tilted h).toMeasure := by
  rw [density,smul_smul,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr h.mean_pos).ne' ENNReal.ofReal_ne_top,one_smul]

theorem valid_two (hp : ∀ᵐ x ∂P.toMeasure, 0 < x.1) : Valid 2 P := by
  refine ⟨hp,?_⟩
  unfold weight
  simp only [show exponent 2 = 0 by norm_num [exponent],Real.rpow_zero]
  exact integrable_const _

theorem critical_unbiased (h : Valid 2 P) : tilted h = P := by
  apply Subtype.ext
  change (tilted h).toMeasure = P.toMeasure
  rw [density]
  simp [mean,weight,show exponent 2 = 0 by norm_num [exponent]]

def shifted (a c L : ℝ) (x : Sample) : Pair :=
  ((1 / boundaryCharge a) • (x.2.1 + c • localCode oneImage),
    dilate L.toNNReal (asPerimeter x.2.2))

theorem shift_eq (ha : 0 < a) (L : ℝ) (x : Sample) :
    shifted a ((Real.log L - Real.log x.1) / (a/2)) L x =
      putLength L (coefficients a L,unit a x) := by
  refine Prod.ext ?_ rfl
  change (1 / boundaryCharge a) • (x.2.1 + ((Real.log L - Real.log x.1) / (a/2)) • localCode oneImage) =
    (1 / boundaryCharge a) • (x.2.1 - (2/a * Real.log x.1) • localCode oneImage +
      (2/a * Real.log L) • localCode oneImage)
  rw [show (Real.log L - Real.log x.1) / (a/2) =
    2/a * Real.log L - 2/a * Real.log x.1 by field_simp]
  congr 1
  module

theorem exponent_eq (ha : 0 < a) : 2 * boundaryCharge a / a - 2 = exponent a := by
  unfold boundaryCharge exponent
  field_simp
  ring

end DiskDet.TripleAction.Strip
