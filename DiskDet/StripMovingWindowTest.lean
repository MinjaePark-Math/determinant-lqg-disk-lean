import DiskDet.StripMovingCharge

/-! Integrating a test invariant under changes of strip origin and additive constant. -/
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

def windowTest (a : ℝ) (F : Pair → ℝ≥0∞) (x : Pair) :=
  (sliceMass x * band a (Palm.charge a) (perimeterMass x)) * F x

theorem windowTest_meas (a : ℝ) {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    Measurable (windowTest a F) :=
  (sliceMass_meas.mul ((band_meas a _).comp perimeterMass_meas)).mul hf

def Stable (a : ℝ) (F : Pair → ℝ≥0∞) (x : Pair) :=
  ∀ b d : ℝ, F (shiftDisk a target b (verticalDisk a d x)) = F x

theorem slice_shifts (a : ℝ) (x : Pair) : Measurable (fun b => sliceMass (shiftDisk a target b x)) := by
  have hh : Continuous (fun b => finite (push (image target b) target x.2)) :=
    push_cont (image_cont target) continuous_const continuous_const
  exact (Measure.measurable_coe region_meas).comp (PerimeterDraw.measurable_length hh)

theorem inside (h : 0 < a) {F : Pair → ℝ≥0∞} {x : Pair} (hs : Stable a F x)
    (hn : finite x.2 ≠ 0) (hr : ∀ᵐ u ∂(finite x.2).toMeasure, regular u) :
    (∫⁻ d, ∫⁻ b : ℝ, windowTest a F (shiftDisk a target b (verticalDisk a d x))
      ∂volume ∂constantMeasure (drift a)) =
      ENNReal.ofReal (Strip.weight a (record x)) * F x := by
  let m := perimeterMass x
  have hm : 0 < m := by
    rw [show m = ((finite x.2).mass : ℝ≥0∞) by rw [FiniteMeasure.ennreal_mass]; rfl]
    exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((finite _).mass_nonzero_iff.mpr hn))
  have ht : m ≠ ∞ := measure_ne_top (finite x.2).toMeasure univ
  have hh (d : ℝ) : (∫⁻ b : ℝ, windowTest a F (shiftDisk a target b (verticalDisk a d x))) =
      (Palm.stretch a d * m * band a (Palm.charge a) (Palm.stretch a d * m)) * F x := by
    have hy : Measurable (fun b => sliceMass (shiftDisk a target b x)) :=
      slice_shifts a x
    have hc : Measurable (fun b => Palm.stretch a d * sliceMass (shiftDisk a target b x)) :=
      measurable_const.mul hy
    unfold Stable at hs
    simp only [windowTest,hs,shifted_slice,shifted_mass]
    rw [lintegral_mul_const _ (hc.mul (measurable_const (a := band a (Palm.charge a) (Palm.stretch a d * perimeterMass x)))),lintegral_mul_const _ hc,
      lintegral_const_mul _ hy,slide target hr a]
  simp_rw [hh]
  have hd : Measurable (fun d => Palm.stretch a d * m) := by unfold Palm.stretch; fun_prop
  rw [lintegral_mul_const _ (show Measurable (fun d => (Palm.stretch a d * m) * band a (Palm.charge a) (Palm.stretch a d * m)) from hd.mul ((band_meas a _).comp hd)),height_band h hm ht]
  have he : m.toReal = (record x).1 := by
    simp only [m,perimeterMass,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,record]
  rw [he]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
