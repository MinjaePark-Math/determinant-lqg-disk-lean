import DiskDet.StripRemoval

/-! Measurable lateral lengths on the existing free-field probability space. -/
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
open Semicircle Real
local notation "B" => BoundaryPoint
local notation "FM" => FiniteMeasure BoundaryPoint
local notation "Flow" => C(ℝ,ℝ)

theorem pointwise_sf (K : Kernel W B) (h : ∀ x, IsFiniteMeasure (K x)) :
    IsSFiniteKernel K := by
  let m := fun x => K x univ + 1
  have hm : Measurable m := (K.measurable_coe MeasurableSet.univ).add measurable_const
  have hp (x) : m x ≠ 0 := by unfold m; positivity
  have hf (x) : m x ≠ ∞ := ENNReal.add_ne_top.mpr ⟨(h x).measure_univ_lt_top.ne,ENNReal.one_ne_top⟩
  let V : Kernel W B := ⟨fun x => (m x)⁻¹ • K x, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact hm.inv.mul (K.measurable_coe hs)⟩
  haveI : IsFiniteKernel V := by
    refine ⟨1,ENNReal.one_lt_top,fun x => ?_⟩
    change (m x)⁻¹ * K x univ ≤ 1
    exact (mul_le_mul_of_nonneg_left (le_add_right (le_refl (K x univ))) (zero_le _)).trans
      (ENNReal.inv_mul_cancel (hp x) (hf x)).le
  have he : V.withDensity (fun x _ => m x) = K := by
    ext x s hs
    rw [Kernel.withDensity_apply _ (show Measurable (Function.uncurry (fun x (_ : B) => m x))
      from hm.comp measurable_fst),withDensity_apply _ hs,setLIntegral_const]
    change m x * ((m x)⁻¹ * K x s) = _
    rw [← mul_assoc,ENNReal.mul_inv_cancel (hp x) (hf x),one_mul]
  exact he ▸ (Kernel.IsSFiniteKernel.withDensity V (f := fun x _ => m x) (fun x _ => hf x))

structure Source where
  value : FreeSample → FiniteMeasure UniformEmbedding.Boundary
  meas : Measurable (fun x => (value x).toMeasure)

def low {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) : Source where
  value := sub ha
  meas := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact (measurable_const (a := (criticalScale a : ℝ≥0∞))).mul
      ((Measure.measurable_coe hs).comp (lengthLimit_meas ha))

def high : Source where
  value := criticalLength
  meas := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact (measurable_const (a := (Semicircle.stretch 2 0 : ℝ≥0∞))).mul
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp
        (Palm.MarkLimit.Block.circle_spec.1.comp measurable_snd)))

def Source.raw (d : Source) (k : ℕ) : Kernel FreeSample B :=
  ⟨fun x => (band k (d.value x)).toMeasure,by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [band,FiniteMeasure.restrict_measure_eq,Measure.restrict_apply hs,
      FiniteMeasure.toMeasure_map]
    exact (Measure.measurable_coe (hs.inter (side_meas k))).comp
      ((Measure.measurable_map _ rim.symm.continuous.measurable).comp d.meas)⟩

instance (d : Source) (k : ℕ) : IsSFiniteKernel (d.raw k) :=
  pointwise_sf _ (fun x => (band k (d.value x)).property)

end Fixed
end Radius
end DiskDet.TripleAction.Strip
