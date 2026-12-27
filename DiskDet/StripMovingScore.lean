import DiskDet.StripMovingCharge

/-! Boundary observation on the chosen interval of strip time. -/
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

def arc : Set U := rim.symm ⁻¹' region

theorem arc_meas : MeasurableSet arc := region_meas.preimage rim.symm.continuous.measurable

def markedTest (a : ℝ) (k : ℝ≥0∞) (G : Record → ℝ≥0∞) (v : U × Record) :=
  arc.indicator (fun _ => (1:ℝ≥0∞)) v.1 * (band a (Palm.charge a) (k * v.2.2 univ) * G v.2)

theorem markedTest_meas (a : ℝ) (k : ℝ≥0∞) {G : Record → ℝ≥0∞} (hg : Measurable G) :
    Measurable (markedTest a k G) :=
  ((measurable_const.indicator arc_meas).comp measurable_fst).mul
    (((band_meas a _).comp (measurable_const.mul ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_snd.snd))).mul (hg.comp measurable_snd))

def markedSum (a : ℝ) (k : ℝ≥0∞) (G : Record → ℝ≥0∞) (p : Record) :=
  ∫⁻ u, markIntegral a (markedTest a k G) (u,p) ∂p.2

def scoreRecord (a : ℝ) (k : ℝ≥0∞) (G : Record → ℝ≥0∞) (p : Record) :=
  (k * p.2 arc * band a (Palm.charge a) (k * p.2 univ)) * G p

theorem score_meas (a : ℝ) (k : ℝ≥0∞) {G : Record → ℝ≥0∞} (hg : Measurable G) :
    Measurable (scoreRecord a k G) :=
  ((measurable_const.mul ((Measure.measurable_coe arc_meas).comp measurable_snd)).mul
    ((band_meas a _).comp (measurable_const.mul ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_snd)))).mul hg

theorem evaluated (a : ℝ) (k : ℝ≥0∞) (G : Record → ℝ≥0∞) (p : Record) :
    k * (∫⁻ u, markedTest a k G (u,p) ∂p.2) = scoreRecord a k G p := by
  have hm : Measurable (arc.indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator arc_meas
  simp only [markedTest]
  rw [lintegral_mul_const _ hm,lintegral_indicator_const arc_meas,one_mul,scoreRecord]
  simp only [mul_assoc]

theorem score_integral (a : ℝ) {k : ℝ≥0∞} (ht : k ≠ ∞) {G : Record → ℝ≥0∞}
    (hg : Measurable G) (p : Record) [IsFiniteMeasure p.2] :
    (∫⁻ d, scoreRecord a k G (Palm.move a d p) ∂constantMeasure (drift a)) =
      k * markedSum a k G p := by
  have hm : Measurable (fun d => Palm.move a d p) :=
    (Palm.move_meas a).comp (measurable_prodMk_left (x := p))
  let H : U → ℝ → ℝ≥0∞ := fun u d => markedTest a k G (u,Palm.move a d p)
  have hh : Measurable (Function.uncurry H) :=
    (markedTest_meas a k hg).comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have he (d : ℝ) : scoreRecord a k G (Palm.move a d p) =
      Palm.stretch a d * (k * (∫⁻ u, H u d ∂p.2)) := by
    rw [← evaluated]
    change k * (∫⁻ u, H u d ∂Palm.stretch a d • p.2) = _
    rw [lintegral_smul_measure,smul_eq_mul,mul_left_comm]
  simp_rw [he]
  have hv : Measurable (fun d => k * ∫⁻ u, H u d ∂p.2) :=
    measurable_const.mul hh.lintegral_prod_left'
  rw [change_charge a hv,lintegral_const_mul' _ _ ht,← lintegral_lintegral_swap hh.aemeasurable]
  rfl

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
