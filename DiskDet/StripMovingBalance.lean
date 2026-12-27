import DiskDet.StripMovingDecoded

/-! Averaging the independent Dirichlet component before the Palm calculation. -/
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

def testBulk (a : ℝ) (F : Pair → ℝ≥0∞) (p : Record) := ∫⁻ y, F (decoded A a y p) ∂Pstd

theorem testBulk_meas (a : ℝ) {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    Measurable (testBulk A a F) :=
  (hf.comp (decoded_meas A a)).lintegral_prod_left'

theorem score_Fubini {g : V × Record → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, scoreRecord a (scale a) (fun p => g (z.1.1,p)) (paired ha (z.1.2,z.2)) ∂infinite a) =
      ∫⁻ p, scoreRecord a (scale a) (fun v => ∫⁻ y, g (y,v) ∂Pstd)
        (paired ha p) ∂Palm.source (drift a) := by
  let H := fun v : V × (V × ℝ) =>
    scoreRecord a (scale a) (fun p => g (v.1,p)) (paired ha v.2)
  have hY : Measurable (fun v : V × (V × ℝ) => paired ha v.2) := (paired_meas ha).comp measurable_snd
  have hH : Measurable H := by
    have he : Measurable (fun v : V × (V × ℝ) => g (v.1,paired ha v.2)) :=
      hg.comp (measurable_fst.prodMk hY)
    exact ((measurable_const.mul ((Measure.measurable_coe arc_meas).comp hY.snd)).mul
      ((band_meas a _).comp (measurable_const.mul
        ((Measure.measurable_coe MeasurableSet.univ).comp hY.snd)))).mul he
  have hp : MeasurePreserving MeasurableEquiv.prodAssoc (infinite a)
      ((Pstd).prod (Palm.source (drift a))) := by
    rw [infinite,← drift_eq]
    exact measurePreserving_prodAssoc _ _ _
  refine Eq.trans (hp.lintegral_comp hH) ?_
  haveI : SigmaFinite (Palm.source (drift a)) := by unfold Palm.source; infer_instance
  rw [lintegral_prod_symm _ hH.aemeasurable]
  apply lintegral_congr
  intro p
  have h : Measurable (fun y => g (y,paired ha p)) := hg.comp measurable_prodMk_right
  simp only [H,scoreRecord]
  rw [lintegral_const_mul _ h]

theorem integrated_score {F : Pair → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, windowTest a F (truncate (polePair A ha z)) ∂infinite a) =
      ∫⁻ p, scoreRecord a (scale a) (testBulk A a F) (paired ha p) ∂Palm.source (drift a) := by
  have hg : Measurable (fun v : V × Record => F (decoded A a v.1 v.2)) :=
    hf.comp (decoded_meas A a)
  refine Eq.trans ?_ (score_Fubini ha hg)
  apply lintegral_congr_ae
  filter_upwards [first_ae a (original_score A ha F)] with z hz
  exact hz z.2

theorem balance {F : Pair → ℝ≥0∞} (hf : Measurable F)
    (hs : ∀ᵐ x ∂(assembled A a (low ha)).toMeasure, Stable a F x)
    {r : ℝ≥0∞} (hr : TargetMean ha (scale a) (testBulk A a F) r) :
    Palm.factor a left right * (peakMass A ha * average A ha F) =
      geometry * (scale a * (Palm.coefficient a * r)) := by
  rw [← windows A ha F hf hs,integrated_score A ha hf]
  exact evaluate_score ha (scale_good ha.2).2 (testBulk_meas A a hf) hr

end Moving
end Reconstruct

end Fixed
end Radius
end DiskDet.TripleAction.Strip
