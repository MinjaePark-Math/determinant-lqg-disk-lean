import DiskDet.StripMovingDiffuse

/-! The extra length factor converts the two-pole height density to the three-pole one. -/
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
open Semicircle Real DiameterGreen DiameterGreen.Grid DiameterGreen.Sampling
variable (A : SmoothBasis) {a b r s : ℝ}
local notation "B" => BoundaryPoint
local notation "Ω" => FreeSample

open FullField

namespace Reconstruct

namespace Moving

open HarmonicMass
local notation "Pstd" => Loops.coordinateLaw 1
variable (c : Sobolev.Chart)

open Metric
local notation "U" => UniformEmbedding.Boundary
local instance : IsProbabilityMeasure Pstd := by unfold Loops.coordinateLaw; infer_instance
variable (ha : a ∈ Ioo (0:ℝ) 2)
local notation "V" => (ℕ → ℝ)
local notation "Record" => ((ℕ → ℝ) × Measure U)
open RadialPairMoment

theorem change_charge (a : ℝ) {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ d, Palm.stretch a d * F d ∂constantMeasure (drift a)) =
      ∫⁻ d, F d ∂constantMeasure (Palm.charge a) := by
  have hs : Measurable (Palm.stretch a) := by unfold Palm.stretch; fun_prop
  rw [constantMeasure,constantMeasure,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (show Measurable (fun d => Palm.stretch a d * F d) from hs.mul hf),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  apply lintegral_congr
  intro d
  simp only [Pi.mul_apply,Palm.stretch,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,effective_charge,show -drift a * d + a/2*d = -(drift a - a/2)*d by ring]

theorem height_band (h : 0 < a) {m : ℝ≥0∞} (hm : 0 < m) (ht : m ≠ ∞) :
    (∫⁻ d, (Palm.stretch a d * m) * band a (Palm.charge a) (Palm.stretch a d * m)
      ∂constantMeasure (drift a)) =
      ENNReal.ofReal (m.toReal ^ exponent a) := by
  have hd : Measurable (fun d => band a (Palm.charge a) (Palm.stretch a d * m)) := by
    apply (band_meas a _).comp
    unfold Palm.stretch
    fun_prop
  have he := change_charge a (F := fun d => m * band a (Palm.charge a) (Palm.stretch a d * m))
    (measurable_const.mul hd)
  simp_rw [mul_assoc]
  rw [he,lintegral_const_mul _ hd,band_integral h _ hm ht,third_exponent h,
    show exponent a = (4/a^2-2)+1 by unfold exponent; ring,
    Real.rpow_add_one (ENNReal.toReal_pos hm.ne' ht).ne',
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),ENNReal.ofReal_toReal ht,mul_comm]

theorem shifted_slice (a : ℝ) (t : Triple) (b d : ℝ) (x : Pair) :
    sliceMass (shiftDisk a t b (verticalDisk a d x)) =
      Palm.stretch a d * sliceMass (shiftDisk a t b x) := by
  rw [sliceMass,sliceMass,shiftDisk,shiftDisk,verticalDisk,push_dilate]
  change ((exp (a/2*d)).toNNReal • finite _).toMeasure region = _
  rw [FiniteMeasure.toMeasure_smul]
  rfl

theorem shifted_mass (a : ℝ) (t : Triple) (b d : ℝ) (x : Pair) :
    perimeterMass (shiftDisk a t b (verticalDisk a d x)) =
      Palm.stretch a d * perimeterMass x := by
  rw [perimeterMass,perimeterMass,← FiniteMeasure.ennreal_mass,
    ← FiniteMeasure.ennreal_mass,mass_shift,ENNReal.coe_mul]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
