import DiskDet.StripMovingTargetBand

/-! Recovering the entire perimeter by translating a unit interval on the strip. -/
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

def region : Set B := {u | time u.val ∈ Icc (0:ℝ) 1}

theorem region_meas : MeasurableSet region :=
  measurableSet_Icc.preimage (show Measurable (fun u : B => time u.val) by
    unfold time
    fun_prop)

def sliceMass (x : Pair) := (finite x.2).toMeasure region
def perimeterMass (x : Pair) := (finite x.2).toMeasure univ

theorem sliceMass_meas : Measurable sliceMass :=
  (Measure.measurable_coe region_meas).comp (PerimeterDraw.measurable_length (show Continuous (fun x : Pair => finite x.2) from continuous_snd))

theorem perimeterMass_meas : Measurable perimeterMass :=
  (Measure.measurable_coe MeasurableSet.univ).comp (PerimeterDraw.measurable_length (show Continuous (fun x : Pair => finite x.2) from continuous_snd))

theorem backward (t : Triple) (b : ℝ) {u : B} (hu : regular u) :
    time (TripleAction.circle (image t b) t u).val = time u.val - b := by
  let v := TripleAction.circle (image t b) t u
  have hv : regular v := (regular_iff t b u).mpr hu
  have h := translate_clock t b (rim v).property.le hv.1 hv.2
  have he : normalize t (image t b) (rim v).val = u.val :=
    normalize_inverse (image t b) t (rim u).property.le
  rw [he] at h
  exact eq_sub_of_add_eq' h.symm

theorem slide (t : Triple) {x : Pair} (hx : ∀ᵐ u ∂(finite x.2).toMeasure, regular u)
    (a : ℝ) : (∫⁻ b : ℝ, sliceMass (shiftDisk a t b x)) = perimeterMass x := by
  let μ := (finite x.2).toMeasure
  let f : ℝ → B → ℝ≥0∞ := fun b u => region.indicator (fun _ => 1)
    (TripleAction.circle (image t b) t u)
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.indicator region_meas).comp (circle_cont
      ((image_cont t).comp continuous_fst) continuous_const continuous_snd).measurable
  have he (b : ℝ) : sliceMass (shiftDisk a t b x) = ∫⁻ u, f b u ∂μ := by
    change (μ.map (TripleAction.circle (image t b) t)) region = _
    rw [← lintegral_indicator_one region_meas,lintegral_map
      (show Measurable (region.indicator (1 : B → ℝ≥0∞)) from measurable_one.indicator region_meas) (continuous_circle _ _).measurable]
    rfl
  simp_rw [he]
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine (lintegral_congr_ae (g := fun _ => 1) ?_).trans (by rw [lintegral_one]; rfl)
  filter_upwards [hx] with u hu
  have hh (b : ℝ) : f b u = (Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ≥0∞)) (time u.val - b) := by
    simp only [f,region,indicator,mem_setOf_eq,backward t b hu]
  simp_rw [hh]
  rw [lintegral_sub_left_eq_self,lintegral_indicator_const measurableSet_Icc,
    Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul]

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
