import DiskDet.StripAdjustedLength
import DiskDet.StripField

/-! Cancellation of the random pin and the Cameron–Martin term in the boundary length. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace DiskDet.TripleAction.Strip
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

open Sobolev ModeChange MobiusChart CriticalLocalization PerimeterDraw NearCritical
open UniformEmbedding SequenceLaw TwoCharge CriticalLength
attribute [local instance] perimeter_countable perimeter_pseudo
  ModeChange.TranslationTail.boundarySecondCountable ModeChange.TranslationTail.boundaryBorel
open scoped BoundedContinuousFunction
namespace Radius
variable {W : Type*} [MeasurableSpace W]

namespace Fixed
open Semicircle Real DiameterGreen.Grid DiameterGreen
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

def circleBase (ha : a ∈ Ioo (0:ℝ) 2) (ω : Ω) :=
  (lengthLimit ha ω).toMeasure.map rim.symm

theorem base_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (circleBase ha) :=
  (Measure.measurable_map _ rim.symm.continuous.measurable).comp (lengthLimit_meas ha)

def edgeFactor (a q : ℝ) (u : B) := (DiameterGreen.factor q a (rim u) : ℝ≥0∞)

theorem edgeFactor_meas (a q : ℝ) : Measurable (edgeFactor a q) :=
  ((DiameterGreen.factor q a).continuous.comp rim.continuous).measurable.coe_nnreal_ennreal

theorem adjusted_base (ha : a ∈ Ioo (0:ℝ) 2) (q : ℝ) :
    ∀ᵐ ω ∂freeSource, circleBase ha (DiameterGreen.adjust A q ω) =
      (circleBase ha ω).withDensity (edgeFactor a q) := by
  filter_upwards [adjust_length A q ha] with ω h
  rw [circleBase,circleBase,h,SequenceLaw.map_density_comp _ rim.symm.continuous.measurable
    (edgeFactor_meas a q)]
  have hf : edgeFactor a q ∘ rim.symm = fun z => (DiameterGreen.factor q a z : ℝ≥0∞) := by
    funext z
    simp [edgeFactor]
  rw [hf]
  rfl

def poleDensity (a : ℝ) (u : B) := ENNReal.ofReal (exp (a/2*(a*Radius.jac u.val)))

theorem poleDensity_meas (a : ℝ) : Measurable (poleDensity a) := by
  unfold poleDensity Radius.jac
  fun_prop

def poleScale (a c : ℝ) :=
  (criticalScale a : ℝ≥0∞) * ENNReal.ofReal (exp (a/2*c))

def twoLength (ha : a ∈ Ioo (0:ℝ) 2) (z : Ω × ℝ) :=
  poleScale a z.2 • (circleBase ha z.1).withDensity (poleDensity a)

theorem twoLength_meas (ha : a ∈ Ioo (0:ℝ) 2) : Measurable (twoLength ha) := by
  apply Measure.measurable_of_measurable_coe
  intro E he
  simp only [twoLength,Measure.smul_apply,smul_eq_mul,withDensity_apply _ he,
    ← lintegral_indicator he]
  exact (show Measurable (fun z : Ω × ℝ => poleScale a z.2) by unfold poleScale; fun_prop).mul
    ((Measure.measurable_lintegral ((poleDensity_meas a).indicator he)).comp
      ((base_meas ha).comp measurable_fst))

def newConstant (a : ℝ) (ω : Ω) (c : ℝ) := c - fullMean A 0 1 ω + drift a * unitShift

def changePin (a : ℝ) (z : Ω × ℝ) :=
  (DiameterGreen.adjust A (drift a) z.1,newConstant A a z.1 z.2)

theorem scale_cancel (a : ℝ) (ω : Ω) (c : ℝ) (u : B) :
    poleScale a (newConstant A a ω c) * (edgeFactor a (drift a) u * poleDensity a u) =
      ((criticalScale a : ℝ≥0∞) * gauge A a ω) * poleWeight a c u := by
  have he : edgeFactor a (drift a) u =
      ENNReal.ofReal (exp (a/2*(drift a * (CayleyKernel.offset u.val - unitShift)))) := rfl
  rw [poleScale,he,poleDensity,gauge,poleWeight,mul_assoc,mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 3
  unfold newConstant
  ring

theorem transformed_eq (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∀ c, twoLength ha (changePin A a (ω,c)) =
      (projection A).transformed ha c ω := by
  filter_upwards [adjusted_base A ha (drift a)] with ω h
  intro c
  change poleScale a (newConstant A a ω c) •
    (circleBase ha (DiameterGreen.adjust A (drift a) ω)).withDensity (poleDensity a) =
    ((pinned A ha ω).map rim.symm).withDensity (poleWeight a c)
  rw [h,← withDensity_mul _ (edgeFactor_meas _ _) (poleDensity_meas _),pinned,Measure.map_smul]
  ext E he
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ he,withDensity_apply _ he,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ← lintegral_const_mul _ (show Measurable (edgeFactor a (drift a) * poleDensity a)
      from (edgeFactor_meas _ _).mul (poleDensity_meas _)),
    ← lintegral_const_mul _ (poleWeight_meas _ _)]
  exact lintegral_congr (scale_cancel A a ω c)

theorem change_length (ha : a ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ ω ∂freeSource, ∀ c, (projection A).freeLength ha c ω =
      twoLength ha (changePin A a (ω,c)) := by
  filter_upwards [(projection A).freeLength_eq ha,transformed_eq A ha] with ω h k c
  exact (h c).trans (k c).symm

end Fixed
end Radius
end DiskDet.TripleAction.Strip
